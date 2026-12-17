// Shared word-level routing for SOP networks and plain GIAs.
// All indices below are graph IDs or port positions. No dependence on a file,
// signal spelling, numerical suffix, lane ordering or fixed bank width.
#ifndef ABC__aig__gia__giaMuxRoute_h
#define ABC__aig__gia__giaMuxRoute_h

namespace Route {
struct Four {
    Pair ctrl;
    std::array<int,4> arm;
};
struct View {
    int ni;
    Vec outputs;
    // Each entry describes a positive AND at exactly this phase.
    std::vector<Pair> prod;
    std::vector<Mux> mux2;
    bool pi(int l) const { return l>=2 && !(l&1) && var(l)<=ni; }
    explicit View(Gia_Man_t *g) : ni(Gia_ManPiNum(g)), prod(2*Gia_ManObjNum(g)), mux2(prod.size()) {
        Gia_Obj_t *p;
        int i;
        Gia_ManForEachAnd(g,p,i) {
            prod[2*i]={Gia_ObjFaninLit0(p,i),Gia_ObjFaninLit1(p,i)};
            if(!Gia_ObjIsMuxType(p) || Gia_ObjRecognizeExor(p,nullptr,nullptr)) continue;
            int t,e;
            int s=Gia_ObjRecognizeMuxLits(g,p,&t,&e);
            mux2[2*i+1]={s,e^1,t^1};
        }
        Gia_ManForEachCo(g,p,i) outputs.push_back(Gia_ObjFaninLit0p(g,p));
    }
    explicit View(Abc_Ntk_t *n) : ni(Abc_NtkPiNum(n)),
          prod(2*(1+ni+Abc_NtkNodeNum(n))), mux2(prod.size()) {
        Vec lit(Abc_NtkObjNumMax(n));
        Abc_Obj_t *obj;
        int i,next=ni+1;
        Abc_NtkForEachPi(n,obj,i) lit[Abc_ObjId(obj)]=2*(i+1);
        Abc_NtkForEachNode(n,obj,i) lit[Abc_ObjId(obj)]=2*next++;
        Abc_NtkForEachPo(n,obj,i)
            outputs.push_back(lit[Abc_ObjFaninId0(obj)]^Abc_ObjFaninC0(obj));
        Abc_NtkForEachNode(n,obj,i) {
            int k=Abc_ObjFaninNum(obj), y=lit[Abc_ObjId(obj)];
            if ((k!=2 && k!=3) || !obj->pData) continue;
            char *sop=(char*)obj->pData;
            auto in=[&](int j){return lit[Abc_ObjFaninId(obj,j)];};
            if(k==2) {
                if(std::strlen(sop)==5 && (sop[3]=='1' || sop[3]=='0') &&
                   (sop[0]=='0' || sop[0]=='1') && (sop[1]=='0' || sop[1]=='1'))
                    prod[y^(sop[3]=='0')]={in(0)^(sop[0]=='0'),in(1)^(sop[1]=='0')};
                else if(!strcmp(sop,"1- 1\n-1 1\n") || !strcmp(sop,"-1 1\n1- 1\n"))
                    prod[y^1]={in(0)^1,in(1)^1};
                continue;
            }
            // Any ordering of the pins in the usual two-cube mux.
            if(std::strlen(sop)!=12 || sop[4]!='1' || sop[10]!='1') continue;
            for(int j=0;j<3;j++) {
                char *l=sop,*h=sop+6;
                if(l[j]=='1') std::swap(l,h);
                if(l[j]!='0' || h[j]!='1') continue;
                int a=(j+1)%3,b=(j+2)%3;
                if(l[a]=='-') std::swap(a,b);
                if(l[a]=='1' && l[b]=='-' && h[a]=='-' && h[b]=='1')
                    mux2[y]={in(j),in(a),in(b)};
            }
        }
    }
    // Decode a balanced OR of four products. Each product has one
    // two-literal selector and one data pin. Require all four minterms
    // of the same PI pair, including phases, in any tree/pin order.
    bool decode(int y, Four &q) const {
        auto [a,b]=prod[y^1];
        if(!a || !prod[a].first || !prod[b].first) return false;
        const int pins[4]={prod[a].first^1,prod[a].second^1,prod[b].first^1,prod[b].second^1};
        unsigned seen=0;
        for(int p:pins) {
            auto [x,z]=prod[p];
            if(!x) return false;
            for(int j=0;j<2;j++,std::swap(x,z)) {
                auto [l,h]=prod[x];
                if(!pi(l&~1) || !pi(h&~1) || var(l)==var(h)) continue;
                if(l>h) std::swap(l,h);
                Pair key{l&~1,h&~1};
                if(seen && key!=q.ctrl) continue;
                int ix=(!(l&1))+2*(!(h&1));
                if((seen>>ix)&1) continue;
                q.ctrl=key;
                q.arm[ix]=z;
                seen|=1u<<ix;
                break;
            }
        }
        return seen==15;
    }
};

struct Guide {
    Vec controls, piNext, poNext;
    int kind=ABC_MUX_BASE;
    bool rotate=false;
    void control(int x) {
        if(std::find(controls.begin(),controls.end(),var(x)-1)==controls.end())
            controls.push_back(var(x)-1);
    }
    bool bind(Vec &next,int i,int j) {
        if(next[i]!=-1 && next[i]!=j) return false;
        next[i]=j;
        return true;
    }
};
using Hint=std::shared_ptr<Guide>;
struct Result {
    Graph graph;
    Hint hint;
    std::string name;
};

struct Builder {
    Graph g;
    Vec depth;
    explicit Builder(int n) : g(Gia_ManStart(n+1024)), depth(n+1) {
        for(int i=0;i<n;i++) Gia_ManAppendCi(g.get());
        Gia_ManHashAlloc(g.get());
    }
    int level(int a) const {return depth[var(a)];}
    int land(int a,int b) {
        int d=1+std::max(level(a),level(b));
        int z=Gia_ManHashAnd(g.get(),a,b);
        if(var(z)==int(depth.size())) depth.push_back(d);
        return z;
    }
    int lor(int a,int b) {return land(a^1,b^1)^1;}
    int add(int a,int b) {return land(land(a,b)^1,lor(a,b));}
    int fold(Vec v,bool isOr) {
        if(v.empty()) return !isOr;
        auto cmp=[&](int a,int b){return level(a)>level(b);};
        std::make_heap(v.begin(),v.end(),cmp);
        auto pop=[&](){std::pop_heap(v.begin(),v.end(),cmp);int x=v.back();v.pop_back();return x;};
        while(v.size()>1) {
            int a=pop(),b=pop();
            v.push_back(isOr?lor(a,b):land(a,b));
            std::push_heap(v.begin(),v.end(),cmp);
        }
        return v[0];
    }
    int any(Vec v) {return fold(std::move(v),true);}
    int all(Vec v) {return fold(std::move(v),false);}
    Graph finish(const Vec &o) {
        Gia_ManHashStop(g.get());
        for(int x:o) Gia_ManAppendCo(g.get(),x);
        return Graph(Gia_ManCleanup(g.get()));
    }
    // Compress the weighted flags with full adders. The maximum attainable
    // sum bounds the number of bits. Overflow is a rotation, not truncation.
    Vec rotate(Vec v,const std::vector<Pair> &flags,int bound) {
        int n=v.size(),k=0;
        while((1<<k)<=bound) ++k;
        Rows bits(k+1);
        for(auto [x,d]:flags)
            for(int i=0;i<k;i++) if((d>>i)&1) bits[i].push_back(x);
        Vec control;
        for(int i=0;i<k;i++) {
            auto &q=bits[i];
            auto pop=[&](){int x=q.back();q.pop_back();return x;};
            while(q.size()>1) {
                std::stable_sort(q.begin(),q.end(),[&](int a,int b){return level(a)>level(b);});
                int a=pop(),b=pop(),c=q.empty()?0:pop();
                int p=add(a,b);
                q.push_back(add(p,c));
                bits[i+1].push_back(lor(land(a,b),land(p,c)));
            }
            control.push_back(q.empty()?0:q[0]);
        }
        if(k>0) {
            int hi=1<<(k-1), rem=hi%n;
            if(hi>=n && (!rem || bound-hi < (rem&-rem))) {
                for(int i=0;i<k-1;i++) if(rem>>i&1)
                    control[i]=lor(control[i],control.back());
                control.pop_back();
            }
        }
        std::vector<Pair> shifts;
        for(int i=0;i<(int)control.size();++i)
            if(control[i]) shifts.push_back({level(control[i]),i});
        std::sort(shifts.begin(),shifts.end());
        Vec w(n);
        for(auto step:shifts) {
            int x=control[step.second],d=(1<<step.second)%n;
            for(int i=0;i<n;i++) w[i]=lor(land(x^1,v[i]),land(x,v[(i+d)%n]));
            v.swap(w);
        }
        return v;
    }
};

// A step has four alternatives: a new word, a fixed displacement of
// the previous word, or a reload from a shared earlier word.
struct Step {
    Pair ctrl;
    std::array<int,4> from{},delta{};
};
struct Chain {
    const View &v;
    Vec ports;
    int enable,n,cut=-1,unit=1,maximum=0;
    std::vector<Step> steps;
    Rows leaves;
    Vec cycle,order;
    Chain(const View &v,Vec group,int en) : v(v),ports(std::move(group)),enable(en),n(ports.size()) {}

    bool analyze(Vec lane) {
        if(n<8 || n>8192) return false;
        // Transport lane labels backwards along the first data arm.
        std::vector<std::array<Vec,4>> arms;
        Rows words;
        while(!v.pi(lane.front())) {
            if(steps.size()>=64 || (steps.size()+1)*size_t(n)>160000) return false;
            Step layer;
            std::array<Vec,4> columns;
            for(int x:lane) {
                Four cell;
                if(!v.decode(x,cell)) return false;
                if(!layer.ctrl.first) layer.ctrl=cell.ctrl;
                if(layer.ctrl!=cell.ctrl) return false;
                for(int a=0;a<4;a++) columns[a].push_back(cell.arm[a]);
            }
            words.push_back(std::move(lane));
            lane=columns[0];
            arms.push_back(std::move(columns));
            steps.push_back(layer);
        }
        if(steps.size()<3) return false;
        std::reverse(steps.begin(),steps.end());
        std::reverse(arms.begin(),arms.end());
        std::reverse(words.begin(),words.end());

        // Equal pin sets define alternative wirings of the same word.
        // A permutation consisting of a single cycle supplies a basis.
        // Verify that every other wiring is a power of this basis.
        std::map<Vec,int> ids;
        Vec index(v.prod.size(),-1);
        std::vector<std::array<Vec,4>> permutations(steps.size());
        auto key=[](Vec a){std::sort(a.begin(),a.end());return a;};
        for(int j=0;j<(int)steps.size();j++) {
            for(int b=0;b<4;b++) {
                const Vec &data=arms[j][b];
                Vec pins=key(data);
                if(std::adjacent_find(pins.begin(),pins.end())!=pins.end()) return false;
                auto it=ids.find(pins);
                int src;
                if(it==ids.end()) {
                    for(int x:data) if(!v.pi(x)) return false;
                    leaves.push_back(data);
                    src=-int(leaves.size());
                    ids.emplace(std::move(pins),src);
                } else src=it->second;
                steps[j].from[b]=src;
                if(b==0 && j>0 && src!=j-1) return false;
                if(src>=0 && src!=j-1) {
                    if(cut<0) cut=src;
                    if(cut!=src) return false;
                }
                const Vec &base=src<0 ? leaves[-1-src] : words[src];
                for(int i=0;i<n;i++) index[base[i]]=i;
                Vec &p=permutations[j][b];
                for(int x:data) p.push_back(index[x]);
                if(cycle.empty()) {
                    int size=1;
                    for(int x=p[0];x!=0;x=p[x]) ++size;
                    if(size==n) cycle=p;
                }
            }
            if(!ids.emplace(key(words[j]),j).second) return false;
        }
        if(cycle.empty()) return false;
        Vec pos(n);
        for(int i=0,x=0;i<n;i++,x=cycle[x]) pos[x]=i;
        for(int j=0;j<(int)steps.size();j++)
            for(int b=0;b<4;b++) {
                const Vec &p=permutations[j][b];
                int d=pos[p[0]];
                for(int i=1;i<n;i++) if((pos[i]+d)%n!=pos[p[i]]) return false;
                steps[j].delta[b]=d;
            }
        // Several generators may describe the same cycle. Prefer small
        // nonnegative displacements to reduce the live adder width.
        Pair best{INT_MAX,INT_MAX};
        Vec bound(steps.size());
        for(int u=1;u<n;u++) if(std::gcd(u,n)==1) {
            int sum=0;
            for(int j=0;j<(int)steps.size();j++) {
                int m=0;
                for(int a=0;a<4;a++) {
                    int src=steps[j].from[a],d=u*steps[j].delta[a]%n;
                    m=std::max(m,d+(src<0?0:bound[src]));
                    sum+=d;
                }
                bound[j]=m;
            }
            Pair score{bound.back(),sum};
            if(score<best) {best=score;unit=u;}
        }
        maximum=best.first;
        for(auto &s:steps) for(int &d:s.delta) d=d*unit%n;
        order.resize(n);
        for(int i=0;i<n;i++) order[pos[i]*unit%n]=i;
        return true;
    }

    // Factor a repeated source into a single word. A data load invalidates
    // all earlier displacements in the segment. Only later keep commands
    // and the last load contribute. The same logic works without a trunk.
    struct Segment { Vec data; std::vector<Pair> terms; int useTrunk=0; };
    Segment segment(Builder &g,int first,int end,const Vec &trunk,int gate) const {
        Segment z;
        std::map<int,Vec> masks;
        std::vector<Pair> loads;
        Vec later;
        for(int j=end-1;j>=first;--j) {
            const auto &s=steps[j];
            int live=g.all(later);
            Vec keep;
            for(int a=0;a<4;a++) {
                int x=g.land(s.ctrl.first^(!(a&1)),s.ctrl.second^(!(a&2)));
                int pred=g.land(live,x),src=s.from[a];
                if(j>first && src==j-1) {
                    keep.push_back(x);
                    if(s.delta[a]) z.terms.emplace_back(pred,s.delta[a]);
                } else {
                    masks[src].push_back(pred);
                    if(s.delta[a]) loads.emplace_back(pred,s.delta[a]);
                }
            }
            if(j>first) later.push_back(g.any(keep));
        }
        for(int d=1;d<n;d<<=1) {
            Vec bits;
            for(auto [x,k]:loads) if(k&d) bits.push_back(x);
            if(!bits.empty()) z.terms.emplace_back(g.any(bits),d);
        }
        std::vector<Pair> use;
        for(auto &m:masks) {
            int pred=g.any(m.second);
            if(m.first>=0) z.useTrunk=pred;
            use.emplace_back(m.first,g.land(pred,gate));
        }
        for(int i=0;i<n;i++) {
            Vec terms;
            for(auto [src,pred]:use) {
                int data=src<0 ? leaves[-src-1][order[i]] : trunk[i];
                terms.push_back(g.land(pred,data));
            }
            z.data.push_back(g.any(terms));
        }
        return z;
    }

    bool build(Builder &g,Guide &guide,Vec &outs) const {
        if(enable!=1) guide.control(enable);
        for(auto it=steps.rbegin();it!=steps.rend();++it) {
            guide.control(it->ctrl.second);
            guide.control(it->ctrl.first);
        }
        for(int i=0;i<n;i++) {
            if(!guide.bind(guide.poNext,ports[i],ports[cycle[i]])) return false;
            for(auto &row:leaves)
                if(!guide.bind(guide.piNext,var(row[i])-1,var(row[cycle[i]])-1)) return false;
        }
        Segment prefix;
        if(cut>=0) prefix=segment(g,0,cut+1,{},1);
        auto final=segment(g,cut+1,steps.size(),prefix.data,enable);
        for(auto [x,d]:prefix.terms)
            final.terms.emplace_back(g.land(x,final.useTrunk),d);
        Vec word=g.rotate(final.data,final.terms,maximum);
        for(int i=0;i<n;i++) outs[ports[order[i]]]=word[i];
        return true;
    }
};

static Result offset(const View &v) {
    std::map<std::tuple<int,int,int>,Pair> keyIndex;
    Rows ports,signals;
    if(v.outputs.size()<8 || v.outputs.size()>32768u) return {};
    for(int o=0;o<(int)v.outputs.size();o++) {
        int y=v.outputs[o],en=1;
        Four cell;
        if(!v.decode(y,cell)) {
            auto [a,b]=v.prod[y];
            if(v.pi(b)) std::swap(a,b);
            if(!v.pi(a) || !v.decode(b,cell)) return {};
            en=a; y=b;
        }
        auto key=std::make_tuple(cell.ctrl.first,cell.ctrl.second,en);
        auto [it,fresh]=keyIndex.emplace(key,Pair{int(ports.size()),en});
        if(fresh) {ports.emplace_back();signals.emplace_back();}
        int j=it->second.first;
        ports[j].push_back(o);signals[j].push_back(y);
    }
    Builder g(v.ni);
    Hint info=std::make_shared<Guide>();
    info->rotate=true;
    info->kind=ABC_MUX_OFFSET;
    info->piNext.assign(v.ni,-1);
    info->poNext.assign(v.outputs.size(),-1);
    Vec outputs(v.outputs.size());
    for(auto &entry:keyIndex) {
        auto [j,en]=entry.second;
        Chain chain(v,ports[j],en);
        if(!chain.analyze(signals[j]) || !chain.build(g,*info,outputs)) return {};
    }
    return {g.finish(outputs),info,"offset"};
}

// Recover a gated rotate / logical shift from all its select layers. A
// power-of-two displacement is identified by the number of guarded wires.
// The unit displacement fixes orientation. Check every permutation and gate
// against that coordinate system, including when PI or PO order is scrambled.
struct Barrel {
    const View &v;
    int n,k=0,mode=0;
    Vec order,data,select;
    explicit Barrel(const View &src) : v(src),n(src.outputs.size()) {}
    bool read() {
        if(n<16 || n>4096) return false;
        while((1<<k)<n) ++k;
        if(v.ni!=n+k+1) return false;
        data=v.outputs;
        select.assign(k,0);
        Rows wire(k,Vec(n)),guard(k,Vec(n));
        Vec idx(v.prod.size(),-1);
        for(int level=0;level<k;level++) {
            Vec prev(n),other(n),flags(n),from(n);
            int s=v.mux2[data[0]].s;
            if(!v.pi(s)) return false;
            for(int j=0;j<n;j++) {
                const auto &m=v.mux2[data[j]];
                if(m.s!=s || idx[m.a]>=0) return false;
                prev[j]=m.a; other[j]=m.b;
                idx[m.a]=j;
            }
            int distance=0;
            for(int j=0;j<n;j++) {
                int x=other[j];
                if(idx[x]<0) {
                    auto [a,b]=v.prod[x];
                    if(idx[a]<0) std::swap(a,b);
                    if(idx[a]<0 || idx[b]>=0 || !v.pi(b) || (mode && mode!=b)) return false;
                    x=a; mode=b;
                    flags[j]=1; distance++;
                }
                from[j]=idx[x];
            }
            if(!distance || (distance&(distance-1)) || distance>=n) return false;
            int bit=0;
            while((1<<bit)<distance) bit++;
            if(select[bit]) return false;
            select[bit]=s; wire[bit].swap(from);guard[bit].swap(flags);
            for(int x:prev) idx[x]=-1;
            data.swap(prev);
        }
        for(int x:data) if(!v.pi(x)) return false;
        std::set<int> all(data.begin(),data.end());
        all.insert(select.begin(),select.end());all.insert(mode);
        if((int)all.size()!=v.ni) return false;
        int start=std::find(guard[0].begin(),guard[0].end(),1)-guard[0].begin();
        order.resize(n);Vec seen(n);
        int lane=start;
        for(int t=0;t<n;t++) {
            if(seen[lane]++) return false;
            order[(n-t)%n]=lane;
            lane=wire[0][lane];
        }
        for(int b=0;b<k;b++) for(int j=0;j<n;j++) {
            int d=1<<b;
            if(wire[b][order[j]]!=order[(n+j-d)%n] || guard[b][order[j]]!=(j<d)) return false;
        }
        return true;
    }

    Result build(int threes,bool skew=false) const {
        Builder g(v.ni);
        Hint info=std::make_shared<Guide>();
        if(threes==2) info->kind=ABC_MUX_RADIX33;
        info->control(mode);
        for(int j=k-1;j>=0;j--) info->control(select[j]);
        Vec x,work(n);
        for(int o:order) x.push_back(data[o]);
        auto digit=[&](const Vec &offset,const Vec &ctrl) {
            Vec gated;
            for(int m:ctrl) gated.push_back(g.land(m,mode));
            for(int j=0;j<n;j++) {
                Vec terms;
                for(int h=0;h<(int)ctrl.size();h++) {
                    int d=offset[h];
                    terms.push_back(g.land(x[(n+j-d)%n],j<d?gated[h]:ctrl[h]));
                }
                work[j]=g.any(terms);
            }
            x.swap(work);
        };
        // For skew, use displacements 0,m,n-m at the highest ternary
        // stage. Otherwise use equally spaced digits. Out-of-range codes
        // fold by n in rotate mode and are disabled in zero-fill mode.
        int low=k-2*threes,m=1<<low;
        int fold=0,carry=0,high=1<<(2*threes);
        int valid=threes==2?9:threes==1?3:1;
        Vec codes;
        if(threes) {
            for(int i=0;i<high;i++) {
                Vec pins;
                for(int j=low;j<k;j++) pins.push_back(select[j]^!((i>>(j-low))&1));
                codes.push_back(g.all(pins));
            }
            fold=skew?select.back():threes==1?codes[3]:
                g.land(select.back(),g.any(Vec(select.begin()+low,select.end()-1)));
        }
        for(int i=0;i<low;i++) {
            int s=select[i],a=s;
            if(threes) {
                if(((valid*m-n)>>i)&1) {
                    a=g.add(s,g.land(fold,carry^1));
                    carry=g.lor(g.land(s,fold),carry);
                } else {
                    a=g.add(s,carry);
                    carry=g.land(s,carry);
                }
            }
            digit({0,1<<i},{a^1,a});
        }
        if(skew) {
            int quarter=select[k-2],half=select[k-1];
            digit({0,m,n-m},{
                g.lor(codes[0],g.land(mode,g.add(codes[3],carry))),
                g.lor(codes[1],g.all({mode,quarter,carry})),
                g.all({half,quarter^1,carry^1})});
        } else for(int t=0;t<threes;t++) {
            int scale=t?3:1;
            Vec ctrls;
            for(int value=0;value<3;value++) {
                Vec base,ext[2];
                for(int j=0;j<valid;j++) if((j/scale)%3==value) base.push_back(codes[j]);
                for(int j=valid;j<high;j++)
                    for(int b=0;b<2;b++) if(((j-valid+b)/scale)%3==value) ext[b].push_back(codes[j]);
                int reload=g.lor(g.land(g.any(ext[0]),carry^1),g.land(g.any(ext[1]),carry));
                ctrls.push_back(g.lor(g.any(base),g.land(mode,reload)));
            }
            digit({0,scale*m,2*scale*m},ctrls);
        }
        for(int i=0;i<n;i++) work[order[i]]=x[i];
        return {g.finish(work),info,skew?"radix-skew":threes==2?"radix-3x3":threes?"radix-3":"wrap"};
    }
    void generate(std::vector<Result> &trials) const {
        // In the two-trit case 8m < n <= 9m; in the one-trit case 2m < n <= 3m.
        if(n<=9*(1<<(k-4))) trials.push_back(build(2));
        if(n<=3*(1<<(k-2))) {
            trials.push_back(build(1));
            trials.push_back(build(1,true));
        }
        trials.push_back(build(0));
    }
};


#ifdef ABC_USE_CUDD
// A proposed symmetry is only a hint. Prove it independently on BOTH
// actual AIGs after all conversions before checking one output per orbit.
static bool permutation(const Vec &p) {
    Vec seen(p.size());
    for(int i:p) if(i<0 || i>=int(p.size()) || seen[i]++) return false;
    return true;
}
static bool equivariant(Gia_Man_t *g,const Guide &proof) {
    Vec rename(Gia_ManObjNum(g),-1);
    rename[0]=0;
    for(int i=0;i<Gia_ManPiNum(g);i++)
        rename[Gia_ManCiIdToId(g,i)]=Gia_ManCiLit(g,proof.piNext[i]);
    Gia_Obj_t *p; int i;
    auto key=[](int x,int y){return Pair{std::min(x,y),std::max(x,y)};};
    std::map<Pair,int> index;
    Gia_ManForEachAnd(g,p,i)
        index[key(Gia_ObjFaninLit0(p,i),Gia_ObjFaninLit1(p,i))]=2*i;
    Gia_ManForEachAnd(g,p,i) {
        auto it=index.find(key(mapped(rename,Gia_ObjFaninLit0(p,i)),mapped(rename,Gia_ObjFaninLit1(p,i))));
        if(it==index.end()) return false;
        rename[i]=it->second;
    }
    Gia_ManForEachCo(g,p,i) {
        Gia_Obj_t *next=Gia_ManCo(g,proof.poNext[i]);
        if(mapped(rename,Gia_ObjFaninLit0p(g,p))!=Gia_ObjFaninLit0p(g,next)) return false;
    }
    return true;
}
static bool evaluate(DdManager *dd,Gia_Man_t *g,const Vec &pos,const Vec &ports,
                     std::vector<DdNode*> &out,Cec_ParLimit_t &limits) {
    Vec uses(Gia_ManObjNum(g));
    for(int o:ports) uses[var(Gia_ObjFaninLit0p(g,Gia_ManCo(g,o)))]++;
    Gia_Obj_t *p;
    int i;
    for(i=Gia_ManObjNum(g)-1;i>0;i--) if(uses[i]) {
        p=Gia_ManObj(g,i);
        if(!Gia_ObjIsAnd(p)) continue;
        ++uses[Gia_ObjFaninId0(p,i)];++uses[Gia_ObjFaninId1(p,i)];
    }
    std::vector<DdNode*> b(uses.size());
    b[0]=Cudd_Not(Cudd_ReadOne(dd));
    Gia_ManForEachCi(g,p,i) b[Gia_ObjId(g,p)]=Cudd_bddIthVar(dd,pos[i]);
    auto read=[&](int l){return Cudd_NotCond(b[var(l)],l&1);};
    auto drop=[&](int lit){
        int j=var(lit);
        if(!--uses[j] && j && Gia_ObjIsAnd(Gia_ManObj(g,j))) Cudd_RecursiveDeref(dd,b[j]);
    };
    Gia_ManForEachAnd(g,p,i) if(uses[i]) {
        if(Cec_ManIsStopped(&limits)) return false;
        int a=Gia_ObjFaninLit0(p,i),z=Gia_ObjFaninLit1(p,i);
        b[i]=Cudd_bddAnd(dd,read(a),read(z));
        if(!b[i]) return false;
        Cudd_Ref(b[i]);
        drop(a); drop(z);
    }
    for(int o:ports) out.push_back(read(Gia_ObjFaninLit0p(g,Gia_ManCo(g,o))));
    return true;
}
static int verify(Gia_Man_t *src,Gia_Man_t *dst,const Guide &hint,Cec_ParLimit_t &limits,bool verbose) {
    int ni=Gia_ManPiNum(src),no=Gia_ManPoNum(src);
    if(ni!=Gia_ManPiNum(dst) || no!=Gia_ManPoNum(dst) || ni>16000) return -1;
    Guide guide=hint;
    Vec ports;
    if(guide.rotate) {
        if(int(guide.piNext.size())!=ni || int(guide.poNext.size())!=no) return -1;
        for(int i=0;i<ni;i++) if(guide.piNext[i]<0) guide.piNext[i]=i;
        if(!permutation(guide.piNext) || !permutation(guide.poNext) ||
           !equivariant(src,guide) || !equivariant(dst,guide)) guide.rotate=false;
    }
    // Equivalent lanes can have different OR trees. In that case prove
    // every output directly, with no assumption of structural symmetry.
    if(guide.rotate) {
        Vec used(no);
        for(int i=0;i<no;i++) if(!used[i]) {
            ports.push_back(i);
            for(int j=i;!used[j];j=guide.poNext[j]) used[j]=1;
        }
    } else {
        for(int i=0;i<no;i++) ports.push_back(i);
    }
    Vec pos(ni,-1);
    int k=0;
    for(int i:guide.controls) if(i>=0 && i<ni && pos[i]<0) pos[i]=k++;
    for(int &v:pos) if(v<0) v=k++;
    if(verbose) Abc_Print(1,"muxsyn exact BDD proof: %d representatives of %d outputs, symmetry %s\n",
                           int(ports.size()),no,guide.rotate?"verified":"unused");
    // Release the manager between unrelated output banks. Sharing within
    // one bank is useful, sharing between independent control cones is small.
    size_t group=guide.rotate?1:ports.size();
    for(size_t i=0;i<ports.size();i+=group) {
        if(Cec_ManIsStopped(&limits)) return -1;
        Vec batch(ports.begin()+i,ports.begin()+std::min(i+group,ports.size()));
        std::unique_ptr<DdManager,decltype(&Cudd_Quit)> dd(Cudd_Init(ni,0,32,262144,256u<<20),Cudd_Quit);
        if(!dd) return -1;
        Cudd_SetMaxLive(dd.get(),4000000);
        std::vector<DdNode*> x,y;
        if(!evaluate(dd.get(),src,pos,batch,x,limits) || !evaluate(dd.get(),dst,pos,batch,y,limits) ||
           Cec_ManIsStopped(&limits)) return -1;
        if(x!=y) return 0;
    }
    return 1;
}
#endif
} // namespace Route
#endif

