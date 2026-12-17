/**CFile****************************************************************
  FileName    [giaMuxSyn.cpp]
  Synopsis    [Multi-output MUX resynthesis for combinational AND-inverter graphs.]
  Description [Keep the original graph live until a lower-cost replacement
               has passed ABC's combinational equivalence checker.]
***********************************************************************/
#include <algorithm>
#include <array>
#include <climits>
#include <cstdint>
#include <cstdlib>
#include <cstring>
#include <tuple>
#include <map>
#include <memory>
#include <numeric>
#include <set>
#include <string>
#include <utility>
#include <vector>
#include "base/main/mainInt.h"
#include "aig/gia/giaAig.h"
#include "giaSynProbe.h"
#include "proof/cec/cec.h"
#ifdef ABC_USE_CUDD
#include "bdd/cudd/cudd.h"
#endif

ABC_NAMESPACE_HEADER_START
extern int Abc_CommandMuxSyn( Abc_Frame_t *, int, char ** );
extern Abc_Ntk_t * Abc_NtkFromDar( Abc_Ntk_t *, Aig_Man_t * );
ABC_NAMESPACE_HEADER_END

ABC_NAMESPACE_IMPL_START
namespace MuxSyn {
using Vec = std::vector<int>;
using Pair = std::pair<int,int>;
using Rows = std::vector<Vec>;
using Word = uint64_t;
struct Stop { void operator()(Gia_Man_t *g) const { Gia_ManStop(g); } };
using Graph = std::unique_ptr<Gia_Man_t, Stop>;
struct Delete { void operator()(Abc_Ntk_t *n) const { Abc_NtkDelete(n); } };
using Network = std::unique_ptr<Abc_Ntk_t, Delete>;

struct Options {
    int mask=31, maxK=10, seconds=120, maxLevel=INT_MAX;
    bool depth=false, verbose=false;
};
struct Mux { int s=0, a=0, b=0; };
static int var(int x) { return x>>1; }
static int mapped(const Vec &m, int x) { return m[var(x)] ^ (x&1); }
static Pair cost(Gia_Man_t *p) { return {Gia_ManAndNum(p),Gia_ManLevelNum(p)}; }
static double sec(abctime t) { return double(Abc_Clock()-t)/CLOCKS_PER_SEC; }

#include "giaMuxRoute.h"
struct Trial {
    Pair cost;
    std::string rule;
    Graph graph;
    Route::Hint hint;
};

// The workspace is an append-only, structurally hashed GIA without COs.
// All CIs precede the ANDs. Literal 0 is false. No Gia_Obj_t pointer into
// this manager may survive an append because ABC can move its object array.
class Search {
    Options opt;
    Graph pool;
    int ni, end;
    Vec outs, refs;
    std::vector<Mux> mux;
    Pair original;
    std::vector<Trial> best;
    int generated=0;
    int And(int x,int y) { return Gia_ManHashAnd(pool.get(),x,y); }
    int Or(int x,int y) { return And(x^1,y^1)^1; }
    int Xor(int x,int y) { return And(Or(x,y),And(x,y)^1); }
    int sel(int s,int l,int h) { return l==h ? l : Or(And(s^1,l),And(s,h)); }
    int sum(Vec a) {
        if(a.empty()) return 0;
        while(a.size()>1) {
            size_t j=0;
            for(size_t i=0;i<a.size();i+=2)
                a[j++]=i+1<a.size()?Or(a[i],a[i+1]):a[i];
            a.resize(j);
        }
        return a.front();
    }
    Pair fan(int id) const {
        Gia_Obj_t *p=Gia_ManObj(pool.get(),id);
        return {Gia_ObjFaninLit0(p,id),Gia_ObjFaninLit1(p,id)};
    }
    bool pi(int lit) const { return lit>=2 && var(lit)<=ni; }
    bool product(int lit) const { return !(lit&1) && var(lit)>ni; }

    // Copy only reachable nodes. Substitutions can refer to freshly appended
    // logic or earlier windows. Detect cycles rather than assuming ID order.
    Graph collect(const Vec &roots,const Vec &subs) {
        Graph g(Gia_ManStart(std::max(64,end+(int)outs.size())));
        Vec map(Gia_ManObjNum(pool.get()),-1), stack;
        map[0]=0;
        for(int i=1;i<=ni;++i) map[i]=Gia_ManAppendCi(g.get());
        Gia_ManHashAlloc(g.get());
        for(int root:roots) {
            stack.push_back(var(root));
            while(!stack.empty()) {
                int v=stack.back();
                if(map[v]>=0) {stack.pop_back(); continue;}
                bool replaced=v<(int)subs.size() && subs[v]>=0;
                Pair f=replaced ? Pair{subs[v],1}:fan(v);
                map[v]=-2;
                int child=map[var(f.first)]<0 ? var(f.first):var(f.second);
                if(map[child]==-2) return {};
                if(map[child]==-1) {stack.push_back(child); continue;}
                map[v]=Gia_ManHashAnd(g.get(),mapped(map,f.first),mapped(map,f.second));
                stack.pop_back();
            }
        }
        Gia_ManHashStop(g.get());
        for(int r:roots) Gia_ManAppendCo(g.get(),mapped(map,r));
        return Graph(Gia_ManCleanup(g.get()));
    }

    void submit(const std::string &rule,const Vec &roots,const Vec &subs={}) {
        if(roots.size()!=outs.size()) return;
        consider(rule,collect(roots,subs),{});
    }
    void consider(const std::string &rule,Graph g,Route::Hint hint) {
        ++generated;
        if(!g) return;
        Pair c=cost(g.get());
        if(opt.verbose)
            Abc_Print(1,"muxsyn trial %-24s AND %d  lev %d\n",rule.c_str(),c.first,c.second);
        if(c>=original || c.second>opt.maxLevel) return;
        // Keep at most three finalists. Reserve a place for distinct
        // families when multiple address splits have the same signature.
        auto family=rule.substr(0,rule.find(' '));
        for(auto &x:best)
            if(x.rule.substr(0,x.rule.find(' '))==family && x.cost==c) return;
        best.push_back({c,rule,std::move(g),std::move(hint)});
        std::stable_sort(best.begin(),best.end(),[](const Trial &a,const Trial &b){return a.cost<b.cost;});
        if(best.size()>3) best.pop_back();
    }

    // Count distinct reachable outputs, processing 64 outputs at a time.
    // At most O(|G|) additional words are necessary even for wide designs.
    std::set<Vec> controls() {
        std::set<Vec> groups;
        Vec count(ni+1);
        int n=outs.size();
        if((uint64_t)end*((n+63)/64)>100000000ULL) return groups;
        std::vector<Word> mask(end);
        for(int j=0;j<n;j+=64) {
            std::fill(mask.begin(),mask.end(),0);
            for(int i=j;i<std::min(n,j+64);++i) mask[var(outs[i])]|=Word(1)<<(i-j);
            for(int v=end-1;v>ni;--v) if(mask[v]) {
                auto [x,y]=fan(v);
                mask[var(x)]|=mask[v]; mask[var(y)]|=mask[v];
            }
            for(int i=1;i<=ni;++i)
                for(Word w=mask[i];w;w&=w-1) ++count[i];
        }
        for(int t:{1,3,n-1,-1}) {
            if(t<0 && n!=1) continue;
            Vec c;
            for(int i=1;i<=ni && c.size()<=96;++i)
                if(t<0 ? refs[i]>1 : count[i]>t) c.push_back(i*2);
            if(!c.empty() && c.size()<=96 && (int)c.size()<ni) groups.insert(c);
        }
        return groups;
    }

    // A signed selector is b(C) XOR OR_i(enable_i(C) AND data_i).
    // A control MUX routes mutually exclusive weights, XOR changes phase,
    // and an AND with a pure control masks the base and all weights.
    struct Form {
        int base=-1;
        std::vector<Pair> w;
        bool valid() const { return base>=0; }
    };
    void signedSelect(const Vec &ctrl) {
        if(ni>(int)outs.size()*32+(int)ctrl.size() || end>600000) return;
        std::vector<Form> forms(end);
        forms[0].base=0;
        for(int i=1;i<=ni;++i) {
            forms[i].base=0;
            if(std::binary_search(ctrl.begin(),ctrl.end(),2*i)) forms[i].base=2*i;
            else forms[i].w.emplace_back(2*i,1);
        }
        auto phase=[&](int x){return forms[var(x)].base^(x&1);};
        for(int v=ni+1;v<end;++v) {
            if(Gia_ManObjNum(pool.get())>4000000) return;
            Form &z=forms[v];
            const auto &m=mux[v];
            if(m.s) {
                const Form &ctl=forms[var(m.s)], &a=forms[var(m.a)], &b=forms[var(m.b)];
                if(!ctl.valid() || !ctl.w.empty() || !a.valid() || !b.valid()) continue;
                // mux[v] describes the complement of the regular AND root.
                int s=phase(m.s);
                size_t i=0,j=0;
                while(i<a.w.size() || j<b.w.size()) {
                    int x=i<a.w.size()?a.w[i].first:INT_MAX;
                    int y=j<b.w.size()?b.w[j].first:INT_MAX;
                    int l=x<=y?a.w[i++].second:0, h=y<=x?b.w[j++].second:0;
                    int w=sel(s,l,h);
                    if(w) z.w.emplace_back(std::min(x,y),w);
                    if(z.w.size()>24) break;
                }
                if(z.w.size()<=24) z.base=sel(s,phase(m.a),phase(m.b))^1;
                continue;
            }
            auto [x,y]=fan(v);
            bool isXor=Gia_ObjRecognizeExor(Gia_ManObj(pool.get(),v),nullptr,nullptr);
            if(isXor) std::tie(x,y)=fan(var(x));
            if(!forms[var(y)].w.empty()) std::swap(x,y);
            const Form &a=forms[var(x)], &b=forms[var(y)];
            if(!a.valid() || !b.valid() || !b.w.empty()) continue;
            if(a.w.empty()) {z.base=v*2; continue;}
            if(isXor) {z.base=Xor(phase(x),phase(y)); z.w=a.w;}
            else {
                z.base=And(phase(x),phase(y));
                for(auto [data,w]:a.w) {
                    int weight=And(w,phase(y));
                    if(weight) z.w.emplace_back(data,weight);
                }
            }
        }
        Vec roots=outs;
        int changed=0;
        for(int &x:roots) {
            const Form &z=forms[var(x)];
            if(!z.valid() || z.w.empty()) continue;
            Vec terms;
            for(auto [data,w]:z.w) terms.push_back(And(data,w));
            x=Xor(phase(x),sum(terms));
            ++changed;
        }
        if(changed) submit("signed C="+std::to_string(ctrl.size()),roots);
    }

    // Distribute a shared output guard across an OR of products, putting
    // the guard next to the product factor with the most fanouts.
    void terms(int x,int depth,Vec &out) const {
        if(depth && product(x^1)) {
            auto [a,b]=fan(var(x));
            terms(a^1,depth-1,out); terms(b^1,depth-1,out);
        } else out.push_back(x);
    }
    void distribute() {
        Vec roots=outs;
        int changed=0;
        for(int &x:roots) if(product(x)) {
            auto [en,t]=fan(var(x));
            if(refs[var(en)]<refs[var(t)]) std::swap(en,t);
            if(refs[var(en)]<4) continue;
            Vec parts,items;
            terms(t,5,parts);
            if(parts.size()<2) continue;
            for(int p:parts) {
                if(!product(p)) break;
                auto [a,b]=fan(var(p));
                if(refs[var(a)]<refs[var(b)]) std::swap(a,b);
                if(refs[var(a)]<4) break;
                items.push_back(And(And(en,a),b));
            }
            if(items.size()==parts.size()) { x=sum(items); ++changed; }
        }
        if(changed) submit("distribute",roots);
    }


    // Probe all control assignments, in 64-bit slices. Data labels are
    // signatures, NOT proofs: final CEC must also consider arbitrary data.
    Rows probe(const Vec &ctrl) const {
        int k=ctrl.size();
        if(k>opt.maxK) return {};  // controls() may return up to 96 bits
        int n=1<<k;
        if(n*outs.size()>50000) return {};
        int blocks=(n+63)/64;
        if(uint64_t(blocks)*end>16000000ULL) return {};
        Vec data{0}, pos(ni+1,-1);
        for(int j=0;j<k;++j) pos[var(ctrl[j])]=j;
        for(int i=1;i<=ni;++i) if(pos[i]<0) data.push_back(2*i);
        std::vector<Word> values(end);
        Rows table(outs.size(),Vec(n));
        int bits=0;
        while((1u<<bits)<data.size()) ++bits;
        auto read=[&](int x){return values[var(x)]^(Word(0)-Word(x&1));};
        for(int block=0;block<blocks;++block) {
            for(int j=0;j<k;++j) {
                Word w=0;
                for(int i=0;i<64;++i) w|=Word(((64*block+i)>>j)&1)<<i;
                values[var(ctrl[j])]=w;
            }
            std::vector<Word> zero(outs.size()),diff(outs.size());
            for(int bit=-2;bit<bits;++bit) {
                for(unsigned j=1;j<data.size();++j)
                    values[var(data[j])]=Word(0)-Word(bit==-1 || (bit>=0 && ((j>>bit)&1)));
                for(int v=ni+1;v<end;++v) {
                    auto [x,y]=fan(v);
                    values[v]=read(x)&read(y);
                }
                for(size_t j=0;j<outs.size();++j) {
                    Word w=read(outs[j]);
                    if(bit==-2) zero[j]=w;
                    else if(bit==-1) diff[j]=w^zero[j];
                    else {
                        w^=zero[j];
                        if(w&~diff[j]) return {};
                        for(int i=0;i<64 && 64*block+i<n;++i)
                            table[j][64*block+i]|=int((w>>i)&1)<<bit;
                    }
                }
            }
            for(size_t j=0;j<outs.size();++j)
                for(int i=0;i<64 && 64*block+i<n;++i) {
                    int &x=table[j][64*block+i];
                    if(x>=(int)data.size() || (x!=0)!=bool((diff[j]>>i)&1)) return {};
                    x=data[x]^int((zero[j]>>i)&1);
                }
        }
        return table;
    }
    Vec decode(const Vec &ctrl,int start,int k) {
        if(k==1) return {ctrl[start]^1,ctrl[start]};
        Vec lo=decode(ctrl,start,k/2), hi=decode(ctrl,start+k/2,k-k/2), r;
        for(int h:hi) for(int l:lo) r.push_back(And(l,h));
        return r;
    }
    static int decCost(int k) {
        return k==1?0:(1<<k)+decCost(k/2)+decCost(k-k/2);
    }
    void decoder(const Vec &ctrl) {
        if(ctrl.size()>(size_t)opt.maxK) return;
        Rows table=probe(ctrl);
        if(table.empty()) return;
        int k=ctrl.size(), width=int(outs.size())<<k;
        // A split mask places boundaries in the PI-ordered address vector.
        std::vector<std::pair<int,Vec>> splits;
        for(int mask=0;mask<(1<<(k-1));++mask) {
            int area=0, left=width, start=0;
            Vec seq;
            for(int i=1;i<=k;++i) if(i==k || (mask>>(i-1)&1)) {
                int w=i-start;
                seq.push_back(w);
                left>>=w; start=i;
                area+=decCost(w)+left*((2<<w)-1);
            }
            splits.emplace_back(area,seq);
        }
        std::sort(splits.begin(),splits.end());
        splits.resize(std::min<size_t>(width<5000?12:3,splits.size()));
        splits.emplace_back(0,Vec{k}); splits.emplace_back(0,Vec(k,1));
        std::set<Vec> seen;
        for(auto &item:splits) {
            const Vec &seq=item.second;
            if(!seen.insert(seq).second) continue;
            Rows tabs=table;
            int start=0;
            std::string name="decoder";
            for(int w:seq) {
                name+=" "+std::to_string(w);
                Vec en=decode(ctrl,start,w);
                start+=w;
                for(Vec &row:tabs) {
                    Vec next;
                    for(size_t off=0;off<row.size();off+=en.size()) {
                        auto beg=row.begin()+off;
                        if(std::all_of(beg,beg+en.size(),[&](int u){return u==*beg;})) {
                            next.push_back(*beg);
                            continue;
                        }
                        // Preserve the first-use order of data sources.
                        std::map<int,size_t> index;
                        Vec sources,terms;
                        Rows gates;
                        for(size_t j=0;j<en.size();++j) if(int u=row[off+j]) {
                            auto pos=index.emplace(u,sources.size());
                            if(pos.second) {sources.push_back(u); gates.emplace_back();}
                            gates[pos.first->second].push_back(en[j]);
                        }
                        for(size_t j=0;j<sources.size();++j)
                            terms.push_back(And(sources[j],sum(gates[j])));
                        next.push_back(sum(terms));
                    }
                    row.swap(next);
                }
            }
            Vec roots;
            for(auto &row:tabs) roots.push_back(row[0]);
            submit(name,roots);
        }
    }

    // Each layer is a conditional permutation. The straight arm fixes the
    // coordinate system. Rows are cycles, independent of PI/PO order.
    struct Layer {
        Vec nodes;
        int prev=-1;
        std::map<int,int> link;
        std::map<int,Pair> mask;
    };
    using Layers=std::map<int,Layer>;
    Layers layers() const {
        Layers ls;
        for(int v=ni+1;v<end;++v) if(pi(mux[v].s))
            ls[mux[v].s].nodes.push_back(2*v+1);
        std::map<int,int> owner;
        for(auto it=ls.begin();it!=ls.end();) {
            auto &nodes=it->second.nodes;
            std::set<int> a,b;
            for(int t:nodes) {
                const auto &m=mux[var(t)];
                a.insert(m.a); b.insert(m.b);
            }
            if(nodes.size()<4 || a.size()!=nodes.size() || a!=b) {it=ls.erase(it); continue;}
            for(int t:nodes) owner[t]=it->first;
            ++it;
        }
        for(auto &[s,g]:ls) {
            std::set<int> from,sources;
            for(int t:g.nodes) {
                int x=mux[var(t)].a, y=x;
                if(!owner.count(x)) {
                    if(!(x&1) || !mux[var(x)].s) break;
                    auto m=mux[var(x)];
                    if(owner.count(m.b) && pi(m.a)) {m.s^=1; std::swap(m.a,m.b);}
                    if(!owner.count(m.a) || !pi(m.s) || !pi(m.b)) break;
                    y=m.a;
                    g.mask[x]={m.s,m.b};
                }
                g.link[x]=y; from.insert(owner.at(y)); sources.insert(y);
            }
            if(g.link.size()==g.nodes.size() && from.size()==1 &&
               sources.size()==ls.at(*from.begin()).nodes.size()) g.prev=*from.begin();
        }
        return ls;
    }
    int testBits(const Vec &bits,int n,uint32_t table) {
        if(table==0) return 0;
        if(n==0) return 1;
        int mid=1<<(n-1);
        return sel(bits[n-1],testBits(bits,n-1,table&((1u<<mid)-1)),
                             testBits(bits,n-1,table>>mid));
    }
    bool window(const Layers &ls,const Vec &trail,Vec &sub) {
        int k=trail.size()/2,m=1<<k;
        const Vec &out=ls.at(trail.back()).nodes;
        int n=out.size();
        Vec data=out;
        Rows perm(2*k,Vec(n));
        std::vector<Pair> preset(n,{-1,-1});
        for(int j=2*k-1;j>=0;--j) {
            const Layer &g=ls.at(trail[j]);
            Vec lo(n);
            std::map<int,int> index;
            for(int i=0;i<n;++i) {
                lo[i]=mux[var(data[i])].a;
                index[lo[i]]=i;
            }
            for(int i=0;i<n;++i) perm[j][i]=index.at(mux[var(data[i])].b);
            data.swap(lo);
            if(j) for(int i=0;i<n;++i) {
                auto mi=g.mask.find(data[i]);
                if(mi!=g.mask.end()) preset[i]=mi->second;
                data[i]=g.link.at(data[i]);
            }
        }
        for(int j=1;j<2*k;++j) if(j!=k)
            for(int i=0;i<n;++i)
                if(perm[j][i]!=perm[j-1][perm[j-1][i]]) return false;
        // A consists of m-cycles. B may splice those cycles together by
        // redirecting at most one predecessor per row, always to a row end.
        const Vec &a=perm[0], &b=perm[k];
        Vec succ(n),rowEnd(n,-1),seen(n);
        for(int i=0;i<n;++i) succ[a[i]]=i;
        Rows rows;
        for(int i=0;i<n;++i) if(!seen[i]) {
            Vec row;
            int p=i,br=-1;
            std::set<Pair> masks;
            do {
                if(seen[p] || int(row.size())>=m) return false;
                if(a[p]!=b[p]) {
                    if(br>=0) return false;
                    br=row.size();
                }
                if(preset[p].first>=0) masks.insert(preset[p]);
                seen[p]=1;
                row.push_back(p); p=succ[p];
            } while(p!=i);
            if(int(row.size())!=m || masks.size()>2) return false;
            if(br>0) std::rotate(row.begin(),row.begin()+br,row.end());
            rowEnd[row.back()]=rows.size();
            rows.push_back(std::move(row));
        }
        for(const Vec &row:rows) if(rowEnd[b[row.front()]]<0) return false;
        Vec bits(trail.begin()+k,trail.end());
        int carry=0;
        // The row shift is (a+b) mod m. Only b can cross row boundaries.
        for(int j=0;j<k;++j) {
            int p=trail[j],q=bits[j],u=Xor(p,q),v=Xor(u,carry);
            carry=Or(And(p,q),And(u,carry));
            Vec tmp(n);
            for(int i=0;i<n;++i) tmp[i]=sel(v,data[i],data[perm[j][i]]);
            data.swap(tmp);
        }
        // Transport conditional presets through the second shift.
        for(const Vec &row:rows) for(int c=0;c<m;++c) {
            std::map<Pair,uint32_t> conditions;
            for(int j=0;j<m;++j) {
                Pair z=preset[row[(c-j+m)%m]];
                if(z.first>=0) conditions[z]|=1u<<j;
            }
            int i=row[c];
            for(auto &[z,truth]:conditions)
                data[i]=sel(And(z.first,testBits(bits,k,truth)),data[i],z.second);
        }
        Vec flags{bits[0]};
        for(int j=1;j<k;++j) {
            Vec tmp;
            for(int t:flags) tmp.push_back(Or(bits[j],t));
            tmp.push_back(bits[j]);
            for(int t:flags) tmp.push_back(And(bits[j],t));
            flags.swap(tmp);
        }
        flags.push_back(0);
        for(auto &row:rows) {
            const Vec &prev=rows[rowEnd[b[row[0]]]];
            for(int c=0;c<m;++c) {
                int i=row[c];
                sub[var(out[i])]=sel(flags[c],data[i],data[prev[c]])^1;
            }
        }
        return true;
    }
    void permute() {
        auto ls=layers();
        Vec sub(end,-1);
        std::set<int> used;
        int fused=0;
        for(int k=5;k>=1;--k) for(auto &[s,g]:ls) {
            if(used.count(s) || g.nodes.size()%(1<<k)) continue;
            Vec path{s};
            while((int)path.size()<2*k) {
                auto &p=ls.at(path.back());
                if(p.prev<0 || used.count(p.prev) || (!p.mask.empty() && (int)path.size()!=k)) break;
                path.push_back(p.prev);
            }
            if((int)path.size()!=2*k) continue;
            std::reverse(path.begin(),path.end());
            if(!window(ls,path,sub)) continue;
            used.insert(path.begin(),path.end()); ++fused;
        }
        if(opt.verbose) Abc_Print(1,"muxsyn permutation layers %d  fused windows %d\n",int(ls.size()),fused);
        if(fused) submit("permutation",outs,sub);
    }


public:
    Search(Gia_Man_t *src,Options pars,Pair init)
        :opt(pars),pool(Gia_ManStart(std::max(64,Gia_ManObjNum(src)))),
         ni(Gia_ManCiNum(src)),original(init) {
        Vec lit(Gia_ManObjNum(src));
        for(int j=0;j<ni;++j) lit[var(Gia_ManCiLit(src,j))]=Gia_ManAppendCi(pool.get());
        Gia_ManHashAlloc(pool.get());
        Gia_Obj_t *obj; int i;
        Gia_ManForEachAnd(src,obj,i) {
            int a=mapped(lit,Gia_ObjFaninLit0(obj,i)),b=mapped(lit,Gia_ObjFaninLit1(obj,i));
            lit[i]=And(a,b);
        }
        Gia_ManForEachCo(src,obj,i)
            outs.push_back(mapped(lit,Gia_ObjFaninLit0(obj,Gia_ObjId(src,obj))));
        end=Gia_ManObjNum(pool.get());
        mux.resize(end); refs.resize(end);
        int count=0;
        for(int v=ni+1;v<end;++v) {
            Gia_Obj_t *p=Gia_ManObj(pool.get(),v);
            auto [x,y]=fan(v);
            ++refs[var(x)]; ++refs[var(y)];
            if(!Gia_ObjIsMuxType(p) || Gia_ObjRecognizeExor(p,nullptr,nullptr)) continue;
            int t,e;
            int s=Gia_ObjRecognizeMuxLits(pool.get(),p,&t,&e);
            mux[v]={s,e^1,t^1};
            ++count;
        }
        for(int x:outs) ++refs[var(x)];
        if(opt.verbose) Abc_Print(1,"muxsyn input AND %d  lev %d  MUX2 %d\n",original.first,original.second,count);
    }
    // Match selectors without constructing or proving any replacement.
    // A complete table has a different data PI in every address/output slot.
    // This is a routing hint only. Synthesis still requires a successful CEC.
    bool recognize(int &nMux, int &bits, int &complete) {
        nMux=bits=complete=0;
        for (const Mux &m:mux) nMux+=m.s!=0;
        bool guard=false;
        for (int x:outs) if(product(x)) {
            auto [a,b]=fan(var(x));
            if(refs[var(a)]<refs[var(b)]) std::swap(a,b);
            if(refs[var(a)]>=4 && product(b^1)) { guard=true; break; }
        }
        for (const Vec &c:controls()) {
            if ((int)c.size()>opt.maxK) continue;
            Rows table=probe(c);
            if (table.empty()) continue;
            std::set<int> used;
            for (const Vec &r:table)
                for (int lit:r) if (var(lit)) used.insert(var(lit));
            if (used.empty()) continue;
            bits=int(c.size());
            if (used.size()==table.size()*table.front().size() && (int)used.size()+bits==ni) {
                complete=1;
                break;
            }
        }
        if(nMux || bits || guard) return true;
        if(outs.size()>=8 && ni<=16000 && end<1000000 && product(outs[0]^1)) {
            Route::Four cell;
            return Route::View(pool.get()).decode(outs[0],cell);
        }
        return false;
    }
    std::vector<Trial> run(std::vector<Route::Result> routes) {
        for(auto &r:routes) if(r.graph) consider(r.name,std::move(r.graph),std::move(r.hint));
        if(opt.mask&1) permute();
        if(opt.mask&2) distribute();
        if(opt.mask&12) for(auto &c:controls()) {
            if(opt.mask&4) signedSelect(c);
            if(opt.mask&8) decoder(c);
        }
        if(opt.verbose) Abc_Print(1,"muxsyn trials %d  finalists %d\n",generated,int(best.size()));
        return std::move(best);
    }
};

static bool plain(Gia_Man_t *g) {
    return g && !Gia_ManRegNum(g) && !g->pManTime && !Gia_ManHasChoices(g)
        && !Gia_ManBufNum(g) && !Gia_ManXorNum(g) && !Gia_ManMuxNum(g)
        && !Gia_ManConstrNum(g) && Gia_ManCoNum(g)>0;
}
static bool compatible(Abc_Ntk_t *x,Abc_Ntk_t *y) {
    if(!y || !Abc_NtkDoCheck(y) || Abc_NtkPiNum(x)!=Abc_NtkPiNum(y) ||
       Abc_NtkPoNum(x)!=Abc_NtkPoNum(y)) return false;
    for(int i=0;i<Abc_NtkPiNum(x);++i)
        if(strcmp(Abc_ObjName(Abc_NtkPi(x,i)),Abc_ObjName(Abc_NtkPi(y,i)))) return false;
    for(int i=0;i<Abc_NtkPoNum(x);++i)
        if(strcmp(Abc_ObjName(Abc_NtkPo(x,i)),Abc_ObjName(Abc_NtkPo(y,i)))) return false;
    return true;
}
static int prove(Gia_Man_t *src,Gia_Man_t *dst,bool partition,Cec_ParLimit_t &limits) {
    if(!plain(dst) || Gia_ManCiNum(src)!=Gia_ManCiNum(dst) ||
       Gia_ManCoNum(src)!=Gia_ManCoNum(dst)) return -1;
    // ABC compares adjacent pairs in a dual-output miter.
    Graph m(Gia_ManMiter(src,dst,0,1,0,0,0));
    if(!m || Gia_ManPoNum(m.get())!=2*Gia_ManPoNum(src)) return -1;
    int n=Gia_ManPoNum(src);
    for(int j=0;j<n;j+=partition?1:n) {
        if(Cec_ManIsStopped(&limits)) return -1;
        Graph cone;
        if(partition) {
            int pair[2]={j*2,j*2+1};
            cone.reset(Gia_ManDupCones(m.get(),pair,2,1));
            if(!cone) return -1;
        }
        Cec_ParCec_t pars;
        Cec_ManCecSetDefaultParams(&pars);
        pars.fSilent=1;
        pars.nBTLimit=1000000;
        int status=Cec_ManVerifyWithLimits(partition?cone.get():m.get(),&pars,&limits,nullptr);
        if(Cec_ManIsStopped(&limits)) return -1;
        if(status!=1) return status;
    }
    return 1;
}
static bool getNumber(const char *str,int lo,int hi,int &value) {
    char *tail=nullptr;
    if(!str || !*str) return false;
    long n=strtol(str,&tail,10);
    if(*tail || n<lo || n>hi) return false;
    value=(int)n;
    return true;
}
// Common engine for the public commands and the structure-aware dispatcher.
// An unchanged strashed input leaves both output pointers empty.
static int run(Abc_Ntk_t *ntk,Gia_Man_t *inputGia,bool gia,Options opt,
               Network &network,Graph &graph,int &kind) {
    kind=ABC_MUX_BASE;
    Graph fromNtk;
    Network strashed;
    std::vector<Route::Result> routes;
    double sopSeconds=0;
    auto route=[&](auto *source,const char *rep) {
        abctime begin=Abc_Clock();
        Route::View v(source);
        auto tView=Abc_Clock();
        routes.push_back(Route::offset(v));
        Route::Barrel shift(v);
        if(shift.read()) shift.generate(routes);
        if(opt.verbose) Abc_Print(1,"muxsyn route %s view %.6f s  generate %.6f s\n",
            rep,double(tView-begin)/CLOCKS_PER_SEC,sec(tView));
    };
    bool foundSop=false;
    if(!gia) {
        if(!ntk || (!Abc_NtkIsStrash(ntk) && !Abc_NtkIsSopLogic(ntk)) || Abc_NtkBoxNum(ntk) ||
           Abc_NtkCiNum(ntk)!=Abc_NtkPiNum(ntk) || Abc_NtkCoNum(ntk)!=Abc_NtkPoNum(ntk) ||
           ntk->nBarBufs || ntk->nBarBufs2 || ntk->pExdc || ntk->pExcare ||
           ntk->nConstrs || (Abc_NtkIsStrash(ntk) && Abc_NtkGetChoiceNum(ntk))) {
            Abc_Print(-1,"muxsyn needs a flat combinational AIG or SOP.\n"); return 1;
        }
        if(Abc_NtkIsSopLogic(ntk)) {
            if((opt.mask&16) && Abc_NtkPoNum(ntk)>=8 && Abc_NtkPiNum(ntk)<=16000 &&
               Abc_NtkObjNumMax(ntk)<1000000) {
                abctime begin=Abc_Clock();
                route(ntk,"SOP");
                sopSeconds=sec(begin);
                // A different SOP encoding may become a recognizable
                // selector only after hashing. Retry the GIA on a miss.
                foundSop=std::any_of(routes.begin(),routes.end(),[](const Route::Result &r){return bool(r.graph);});
            }
            Network copy(Abc_NtkDup(ntk));
            Abc_NtkCleanCopy(ntk);
            if(!copy) return 1;
            strashed.reset(Abc_NtkStrash(copy.get(),0,1,0));
            if(!strashed) return 1;
            ntk=strashed.get();
        }
        fromNtk.reset(Abc_NtkStrashToGia(ntk));
    }
    Gia_Man_t *src=gia?inputGia:fromNtk.get();
    if(!plain(src)) {
        Abc_Print(-1,"muxsyn needs a plain combinational AND-inverter graph without choices or constraints.\n"); return 1;
    }
    abctime start=Abc_Clock();
    Pair init=cost(src);
    if(!init.first) {
        if(strashed) network=std::move(strashed);
        return 0;
    }
    bool ordered=true;
    for(int i=0;i<Gia_ManPiNum(src);i++) if(Gia_ManCiLit(src,i)!=2*(i+1)) {ordered=false;break;}
    if(ordered && !foundSop && (opt.mask&16) && Gia_ManPoNum(src)>=8 && Gia_ManPiNum(src)<=16000 &&
       Gia_ManObjNum(src)<1000000) route(src,"AIG");
    if(opt.depth) opt.maxLevel=std::min(opt.maxLevel,init.second);
    auto trials=Search(src,opt,init).run(std::move(routes));
    if(opt.verbose) Abc_Print(1,"muxsyn search %.4f s\n",sec(start)+sopSeconds);
    Cec_ParLimit_t limits={};
    limits.TimeToStop=Abc_Clock()+abctime(opt.seconds)*CLOCKS_PER_SEC;
    for(auto &t:trials) {
        if(Cec_ManIsStopped(&limits)) break;
        Gia_Man_t *g=t.graph.get();
        g->pName=Abc_UtilStrsav(src->pName);
        g->pSpec=Abc_UtilStrsav(src->pSpec);
        Network net;
        Graph roundTrip;
        if(!gia) {
            Aig_Man_t *aig=Gia_ManToAig(g,0);
            if(!aig) continue;
            net.reset(Abc_NtkFromDar(ntk,aig));
            Aig_ManStop(aig);
            if(!compatible(ntk,net.get())) continue;
            roundTrip.reset(Abc_NtkStrashToGia(net.get()));
            g=roundTrip.get();
        }
        if(!plain(g)) continue;
        Pair finalCost=cost(g);
        if(finalCost>=init || finalCost.second>opt.maxLevel) continue;
        abctime check=Abc_Clock();
        bool split=t.rule.find("signed")==0 && Gia_ManPoNum(src)>=32;
        int status;
#ifdef ABC_USE_CUDD
        if(t.hint) status=Route::verify(src,g,*t.hint,limits,opt.verbose);
        else
#endif
            status=prove(src,g,split,limits);
        if(opt.verbose || status!=1)
            Abc_Print(1,"muxsyn CEC %s  %s  %.4f s\n",
                      status==1?"proved":status==0?"different":"undecided",t.rule.c_str(),sec(check));
        if(status!=1) continue;
        if(t.hint) kind=t.hint->kind;
        if(gia) graph=std::move(t.graph);
        else network=std::move(net);
        Abc_Print(1,"muxsyn accepted %s  AND %d -> %d  lev %d -> %d  CEC proved\n",
                  t.rule.c_str(),init.first,finalCost.first,init.second,finalCost.second);
        return 0;
    }
    if(strashed) network=std::move(strashed);
    if(opt.verbose) Abc_Print(1,"muxsyn unchanged  AND %d  lev %d\n",init.first,init.second);
    return 0;
}

static int command(Abc_Frame_t *frame,int argc,char **argv) {
    bool gia=argv[0][0]=='&';
    Options opt;
    auto help=[&](int rc){
        Abc_Print(1,"usage: %s [-m mask] [-k bits] [-c seconds] [-l levels] [-dvh]\n",argv[0]);
        Abc_Print(1,"       multi-output MUX resynthesis of %s, with mandatory CEC\n",
                     gia?"a combinational GIA (&get)":"a combinational SOP or strashed network");
        Abc_Print(1,"  -m   rule mask: 1 permutation, 2 distribute, 4 signed, 8 decoder, 16 word routing [31]\n");
        Abc_Print(1,"  -k   maximum address bits for decoder search, 0..10 [10]\n");
        Abc_Print(1,"  -c   shared CEC time budget in seconds, 1..86400 [120]\n");
        Abc_Print(1,"  -l   maximum accepted level [unlimited]\n");
        Abc_Print(1,"  -d   keep or reduce original depth\n  -v   show candidates and proof statistics\n");
        return rc;
    };
    Extra_UtilGetoptReset();
    int c;
    while((c=Extra_UtilGetopt(argc,argv,"m:k:c:l:dvh"))!=EOF) {
        switch(c) {
        case 'm': if(!getNumber(globalUtilOptarg,1,31,opt.mask)) return help(1); break;
        case 'k': if(!getNumber(globalUtilOptarg,0,10,opt.maxK)) return help(1); break;
        case 'c': if(!getNumber(globalUtilOptarg,1,86400,opt.seconds)) return help(1); break;
        case 'l': if(!getNumber(globalUtilOptarg,0,INT_MAX-1,opt.maxLevel)) return help(1); break;
        case 'd': opt.depth=true; break;
        case 'v': opt.verbose=true; break;
        case 'h': return help(0);
        default: return help(1);
        }
    }
    if(globalUtilOptind!=argc) return help(1);
    Network network;
    Graph graph;
    int kind;
    int status=run(Abc_FrameReadNtk(frame),gia?Abc_FrameReadGia(frame):nullptr,
                   gia,opt,network,graph,kind);
    if(network) Abc_FrameReplaceCurrentNetwork(frame,network.release());
    if(graph) Abc_FrameUpdateGia(frame,graph.release());
    return status;
}
} // namespace MuxSyn

Abc_Ntk_t * Abc_MuxSynApply( Abc_Ntk_t *base, int keepDepth, int *kind )
{
    if(!kind || !base || !Abc_NtkIsStrash(base)) return nullptr;
    MuxSyn::Network copy(Abc_NtkDup(base)), result;
    Abc_NtkCleanCopy(base);
    if(!copy) return nullptr;
    MuxSyn::Graph unused;
    MuxSyn::Options opt;
    opt.depth=keepDepth!=0;
    if(MuxSyn::run(copy.get(),nullptr,false,opt,result,unused,*kind)) return nullptr;
    return result ? result.release() : copy.release();
}

int Gia_MuxSynProbe(Gia_Man_t *g, int *pnMuxes, int *pnBits, int *pfComplete)
{
    *pnMuxes=*pnBits=*pfComplete=0;
    if(!MuxSyn::plain(g) || !Gia_ManAndNum(g)) return 0;
    return MuxSyn::Search(g, MuxSyn::Options{}, MuxSyn::cost(g)).recognize(*pnMuxes,*pnBits,*pfComplete);
}

int Abc_CommandMuxSyn( Abc_Frame_t *pAbc, int argc, char **argv )
{
    return MuxSyn::command(pAbc,argc,argv);
}
ABC_NAMESPACE_IMPL_END

