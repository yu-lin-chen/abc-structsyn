/**CFile****************************************************************
  FileName    [giaCubeSyn.cpp]
  Synopsis    [Cofactor extraction and joint factoring of addressed cubes.]
  Description [A row is an address, a column an output, and a nonempty
    cell a product of three row controls and three data literals.
    Read the current SOP or extract exact cofactors of the current AIG.]
***********************************************************************/
#include <algorithm>
#include <array>
#include <climits>
#include <cmath>
#include <cstdint>
#include <cstdlib>
#include <cstring>
#include <map>
#include <memory>
#include <numeric>
#include <queue>
#include <random>
#include <set>
#include <utility>
#include <vector>
#include "base/main/mainInt.h"
#include "aig/gia/giaAig.h"
#include "giaSynProbe.h"
#include "proof/cec/cec.h"

ABC_NAMESPACE_HEADER_START
extern int Abc_CommandCubeSyn(Abc_Frame_t *, int, char **);
extern Abc_Ntk_t *Abc_NtkFromDar(Abc_Ntk_t *, Aig_Man_t *);
extern Abc_Ntk_t *Abc_NtkDC2(Abc_Ntk_t *, int, int, int, int, int);
ABC_NAMESPACE_HEADER_END

ABC_NAMESPACE_IMPL_START
namespace CubeSyn {
using namespace std;
using Vec = vector<int>;
using Pair = pair<int, int>;
struct Stop {
    void operator()(Gia_Man_t *g) const { Gia_ManStop(g); }
};
struct Delete {
    void operator()(Abc_Ntk_t *n) const { Abc_NtkDelete(n); }
};
using Graph = unique_ptr<Gia_Man_t, Stop>;
using Network = unique_ptr<Abc_Ntk_t, Delete>;
struct Options {
    int k = 8, off = 0, limit = INT_MAX;
    bool fast = false, polish = true, verbose = false;
    Vec addr;
    int bit(int i) const { return addr.empty() ? off+i : addr[i]; }
};
static bool plain(Gia_Man_t *g) {
    return g && !Gia_ManRegNum(g) && !g->pManTime && !Gia_ManHasChoices(g) && !Gia_ManBufNum(g) &&
           !Gia_ManMuxNum(g) && !Gia_ManXorNum(g) && !Gia_ManConstrNum(g) && Gia_ManCoNum(g) > 0;
}

// Propagate constants for one address. Keep signed edges until each
// output is inspected so that complemented internal signals can cancel.
// Accept only false or a conjunction of exactly six distinct variables.
// The same procedure is an exact equivalence check on rebuilt graphs.
using Matrix = vector<vector<Vec>>;
static bool extract(Gia_Man_t *g, const Options &op, Matrix &out) {
    int n = Gia_ManObjNum(g), m = Gia_ManPoNum(g), na = 1 << op.k;
    Vec remap(n), input(n, -1), stamp(n, -1), stack;
    vector<Pair> fan(n);
    out.assign(m, vector<Vec>(na));
    Gia_Obj_t *obj;
    int i;
    Gia_ManForEachCi(g, obj, i) {
        int id = Gia_ObjId(g, obj);
        input[id] = i;
        remap[id] = 2 * id;
    }
    auto lit = [&](int l) { return remap[l >> 1] ^ (l & 1); };
    for (int a = 0; a < na; a++) {
        for (int b = 0; b < op.k; b++)
            remap[Gia_ManCiIdToId(g, op.bit(b))] = (a >> (op.k - 1 - b)) & 1;
        Gia_ManForEachAnd(g, obj, i) {
            int x = lit(Gia_ObjFaninLit0(obj, i)), y = lit(Gia_ObjFaninLit1(obj, i));
            if (x == 0 || y == 0 || x == (y ^ 1))
                remap[i] = 0;
            else if (x == 1 || x == y)
                remap[i] = y;
            else if (y == 1)
                remap[i] = x;
            else {
                remap[i] = 2 * i;
                fan[i] = {x, y};
            }
        }
        Gia_ManForEachCo(g, obj, i) {
            int y = lit(Gia_ObjFaninLit0p(g, obj));
            if (y == 0)
                continue;
            Vec &term = out[i][a];
            stack.push_back(y);
            while (!stack.empty()) {
                int x = stack.back();
                stack.pop_back();
                int v = x >> 1;
                if (!v)
                    return false;
                if (input[v] >= 0) {
                    // Signed PI index, odd for a positive literal.
                    int k = input[v] * 2 + 1 - (x & 1);
                    if (find(term.begin(), term.end(), k) != term.end())
                        continue;
                    if (term.size() == 6 || find(term.begin(), term.end(), k ^ 1) != term.end())
                        return false;
                    term.push_back(k);
                } else {
                    if (x & 1)
                        return false;
                    if (stamp[v] == a * m + i)
                        continue;
                    stamp[v] = a * m + i;
                    stack.push_back(fan[v].first);
                    stack.push_back(fan[v].second);
                }
            }
            if (term.size() != 6)
                return false;
            sort(term.begin(), term.end());
        }
    }
    return true;
}
// Addresses occupy endpoints [0,256). Outputs start at 256. There
// are at most 28 distinct data PIs, each with two possible phases.
constexpr int L = 56, P = L * L;
struct Clause {
    int end[2], lit[3], pair[3];
};
struct Problem {
    int M;
    vector<Clause> ts;
};
// Each endpoint pays for each distinct active label. A pair also costs
// one global AND unless every use can extend a local singleton.

struct Sol {
    const vector<Clause> &ts;
    const int N, M;
    vector<int> singles, pairs, demand;
    vector<uint64_t> byLit, chosen;
    vector<int> assign;
    int n1 = 0, n2 = 0, ng = 0;
    explicit Sol(const Problem &q)
        : ts(q.ts), N(q.ts.size()), M(q.M), singles((M + 256) * L), pairs((M + 256) * P), demand(P),
          byLit((M + 256) * L), chosen(M + 256), assign(N, -1) {}
    static int key(int x, int y) { return min(x, y) * L + max(x, y); }
    inline void inc(int p) { ng += !demand[p]++; }
    inline void dec(int p) { ng -= !--demand[p]; }
    inline int mod_single(int v, int x) {
        if (singles[v * L + x])
            return 0;
        int delta = 1;
        for (uint64_t u = byLit[v * L + x] & ~chosen[v]; u; u &= u - 1)
            delta -= demand[key(x, __builtin_ctzll(u))] == 1;
        return delta;
    }
    inline void add_single(int v, int x) {
        if (!singles[v * L + x]++) {
            n1++;
            chosen[v] |= 1ull << x;
            for (uint64_t u = byLit[v * L + x] & ~chosen[v]; u; u &= u - 1)
                dec(key(x, __builtin_ctzll(u)));
        }
    }
    inline void sub_single(int v, int x) {
        if (!--singles[v * L + x]) {
            n1--;
            chosen[v] ^= 1ull << x;
            for (uint64_t u = byLit[v * L + x] & ~chosen[v]; u; u &= u - 1)
                inc(key(x, __builtin_ctzll(u)));
        }
    }
    inline uint64_t mask(int p) { return (1ull << (p / L)) | (1ull << (p % L)); }
    inline int mod_pair(int v, int p) {
        if (pairs[v * P + p])
            return 0;
        return 1 + (!(chosen[v] & mask(p)) && demand[p] == 0);
    }
    inline void add_pair(int v, int p) {
        if (!pairs[v * P + p]++) {
            n2++;
            byLit[v * L + p / L] |= 1ull << (p % L);
            byLit[v * L + p % L] |= 1ull << (p / L);
            if (!(chosen[v] & mask(p)))
                inc(p);
        }
    }
    inline void sub_pair(int v, int p) {
        if (!--pairs[v * P + p]) {
            n2--;
            byLit[v * L + p / L] ^= 1ull << (p % L);
            byLit[v * L + p % L] ^= 1ull << (p / L);
            if (!(chosen[v] & mask(p)))
                dec(p);
        }
    }
    inline int cost() const { return n1 + n2 + ng + N - M; }
    // 0..2 = pair at address, singleton at output; 3..5 = reverse.
    // 6..11 = both pairs, one common literal.
    inline void add(int j, int a) {
        assign[j] = a;
        auto &t = ts[j];
        if (a < 6) {
            int e = a / 3;
            add_pair(t.end[e], t.pair[a % 3]);
            add_single(t.end[1 - e], t.lit[a % 3]);
        } else {
            int i = (a - 6) / 2;
            add_pair(t.end[0], t.pair[i]);
            add_pair(t.end[1], t.pair[(i + 1 + a % 2) % 3]);
        }
    }
    inline void sub(int j) {
        int a = assign[j];
        auto &t = ts[j];
        if (a < 6) {
            int e = a / 3;
            sub_pair(t.end[e], t.pair[a % 3]);
            sub_single(t.end[1 - e], t.lit[a % 3]);
        } else {
            int i = (a - 6) / 2;
            sub_pair(t.end[0], t.pair[i]);
            sub_pair(t.end[1], t.pair[(i + 1 + a % 2) % 3]);
        }
    }
};
// Sweep the six disjoint assignments with a decreasing exploration rate.
// Only the current edge is removed before recomputing its marginal cost.
static Vec pack(const Problem &q, bool fast) {
    const auto &ts = q.ts;
    int N = ts.size(), steps = fast ? 96 : 420, count = fast ? 1 : 2, best = INT_MAX;
    Vec plan;
    for (int seed = 0; seed < count; ++seed) {
        mt19937 rng(123 + seed);
        vector<int> ord(N);
        iota(ord.begin(), ord.end(), 0);
        Sol sol(q);
        for (int j = 0; j < N; j++)
            sol.add(j, rng() % 3);
        for (int i = 0; i < steps; i++) {
            shuffle(ord.begin(), ord.end(), rng);
            double temp = (.5 + seed % 4 * .03) * pow(.109, double(i) / steps);
            double wtab[16];
            for (int x = 0; x < 16; x++)
                wtab[x] = exp(-x / temp);
            int limit = i < steps / 4 ? 3 : 6;
            for (int j : ord) {
                auto &t = ts[j];
                sol.sub(j);
                int price[6];
                for (int e = 0; e < 2; ++e)
                    for (int k = 0; k < 3; ++k) {
                        price[e * 3 + k] =
                            sol.mod_pair(t.end[e], t.pair[k]) + sol.mod_single(t.end[1 - e], t.lit[k]);
                    }
                int lo = *min_element(price, price + limit);
                double pref[6], s = 0;
                for (int c = 0; c < limit; c++)
                    pref[c] = s += wtab[min(15, price[c] - lo)];
                double r = double(rng()) / 4294967296. * s;
                int c = 0;
                while (c < limit - 1 && pref[c] <= r)
                    c++;
                sol.add(j, c);
            }
            int score = sol.cost();
            if (score < best && (i % 10 == 9 || i + 1 == steps)) {
                best = score;
                plan = sol.assign;
            }
        }
    }
    return plan;
}
// Remove an entire shared label, or force all its potential users
// onto one pair. Roll back changes that exceed the current move budget.
struct Move : Sol {
    vector<vector<int>> litTerms, pairTerms, allPairs;
    vector<int> perm;
    mt19937 rng;
    Move(const Problem &q, int seed)
        : Sol(q), litTerms((M + 256) * L), pairTerms((M + 256) * P), allPairs(P), rng(seed) {
        for (int j = 0; j < N; j++) {
            auto &t = ts[j];
            for (int k = 0; k < 3; k++) {
                for (int v : t.end) {
                    litTerms[v * L + t.lit[k]].push_back(j);
                    pairTerms[v * P + t.pair[k]].push_back(j);
                }
                allPairs[t.pair[k]].push_back(j);
            }
        }
        for (int j = 0; j < (int)litTerms.size(); ++j)
            if (!litTerms[j].empty())
                perm.push_back(j);
        for (int j = 0; j < P; j++)
            if (!allPairs[j].empty())
                perm.push_back(-1 - j);
    }
    double uni() { return rng() / 4294967296.; }
    int bestOption(int j, int ban = -9999999, bool allowDbl = false) {
        auto &t = ts[j];
        int winner = -1, best = 1e8;
        int pq[2][3];
        for (int e = 0; e < 2; e++)
            for (int k = 0; k < 3; k++) {
                int a = t.end[e], b = t.end[1 - e], p = t.pair[k];
                pq[e][k] = mod_pair(a, p) + 100 * ((ban == -1 - p) && !(chosen[a] & mask(p)));
                int d = pq[e][k] + mod_single(b, t.lit[k]) + 100 * (ban == b * L + t.lit[k]);
                int cost = 65536 * d + int(rng() & 65535);
                if (cost < best)
                    winner = 3 * e + k, best = cost;
            }
        if (allowDbl)
            for (int k = 0; k < 3; k++)
                for (int l = 0; l < 2; l++) {
                    int cost = 65536 * (pq[0][k] + pq[1][(k + 1 + l) % 3]) + 17000 + (rng() & 65535);
                    if (cost < best)
                        winner = 6 + 2 * k + l, best = cost;
                }
        return winner;
    }
    bool touch(int j, int ban) {
        auto &t = ts[j];
        int c = assign[j];
        if (ban >= 0)
            return c < 6 && t.end[1 - c / 3] * L + t.lit[c % 3] == ban;
        int p = -1 - ban;
        if (c < 6)
            return t.pair[c % 3] == p && !(chosen[t.end[c / 3]] & mask(p));
        int i = (c - 6) / 2;
        return (t.pair[i] == p && !(chosen[t.end[0]] & mask(p))) ||
               (t.pair[(i + 1 + c % 2) % 3] == p && !(chosen[t.end[1]] & mask(p)));
    }
    Vec go(const Vec &initial, int rounds) {
        for (int j = 0; j < N; ++j)
            add(j, initial[j]);
        vector<int> order(N), slot;
        iota(order.begin(), order.end(), 0);
        for (int i = 0; i < (int)pairTerms.size(); ++i)
            if (pairTerms[i].size() >= 2)
                slot.push_back(i);
        vector<int> group, old, record = assign;
        int best = cost();

        for (int it = 0; it < rounds; it++) {
            const bool doubles = true;
            bool exploratory = it < rounds * 3 / 4;
            double loose = exploratory ? .015 * (1. - (it % 20) / 20.) : 0.;
            if (it % 20 == 0)
                for (int j = 0; j < N; ++j)
                    if (record[j] != assign[j])
                        sub(j), add(j, record[j]);
            shuffle(perm.begin(), perm.end(), rng);
            for (int ban : perm) {
                if (ban >= 0 ? !singles[ban] : !demand[-1 - ban])
                    continue;
                group.clear();
                for (auto j : ban >= 0 ? litTerms[ban] : allPairs[-1 - ban])
                    if (touch(j, ban))
                        group.push_back(j);
                int before = cost();
                shuffle(group.begin(), group.end(), rng);
                old.clear();
                for (auto j : group)
                    old.push_back(assign[j]), sub(j);
                for (auto j : group)
                    add(j, bestOption(j, ban, doubles));
                int diff = cost() - before;
                if (diff > 1 || (diff == 1 && uni() > loose) || (diff == 0 && uni() < .14)) {
                    for (int i = 0; i < (int)group.size(); i++) {
                        int j = group[i];
                        sub(j);
                        add(j, old[i]);
                    }
                }
            }
            // Coalesce repeated pairs across rows or columns in a single move.
            shuffle(slot.begin(), slot.end(), rng);
            for (int l : slot) {
                if (pairs[l] == (int)pairTerms[l].size())
                    continue;
                int v = l / P, p = l % P;
                group.clear();
                old.clear();
                int before = cost();
                for (int j : pairTerms[l]) {
                    auto &t = ts[j];
                    int i = t.pair[0] == p ? 0 : t.pair[1] == p ? 1 : 2;
                    int c = 3 * (v >= 256) + i;
                    if (assign[j] == c)
                        continue;
                    group.push_back(j);
                    old.push_back(assign[j]);
                    sub(j);
                    add(j, c);
                }
                int diff = cost() - before;
                if (diff > 1 || (diff == 1 && uni() > loose * .4) || (diff == 0 && uni() < .5)) {
                    for (int i = 0; i < (int)group.size(); i++) {
                        int j = group[i];
                        sub(j);
                        add(j, old[i]);
                    }
                }
            }
            shuffle(order.begin(), order.end(), rng);
            for (int j : order) {
                int start = cost(), o = assign[j];
                sub(j);
                int opt = bestOption(j, -9999999, doubles);
                add(j, opt);
                if (cost() > start)
                    sub(j), add(j, o);
            }
            if (cost() < best) {
                best = cost();
                record = assign;
            }
        }
        return record;
    }
};
// Project the per-triple decision onto the set of shared products.
// A variable pays once for all clauses it can serve. Each clause then
// takes its cheapest remaining implementation, including private products.
struct Use {
    int j, b;
};
// Six bits per block represent the three splits in each orientation.
// The blocks record purchased singletons, local pairs and global pairs.
struct Prices {
    unsigned char av[64] = {}, score[1 << 18] = {};
    int opts[1 << 18] = {};
    Prices() {
        for (int s = 0; s < 64; s++)
            for (int i = 0; i < 6; i++)
                if ((s >> ((1 - i / 3) * 3)) & (7 ^ (1 << (i % 3))))
                    av[s] |= 1 << i;
        for (int f = 0; f < (1 << 18); f++) {
            int s = f & 63, p = (f >> 6) & 63, a = av[s] | (f >> 12);
            int c = 3, o = 0;
            auto put = [&](int i, int value) {
                if (value < c)
                    o = 0, c = value;
                if (value == c)
                    o |= 1 << i;
            };
            for (int i = 0; i < 6; i++)
                put(i, (!(s >> i & 1)) + ((p >> i & 1) ? 0 : 1 + (!(a >> i & 1))));
            for (int i = 0; i < 3; i++)
                for (int j = 0; j < 2; j++)
                    if ((p >> i & 1) && (p >> (3 + (i + 1 + j) % 3) & 1))
                        put(6 + 2 * i + j, 0);
            score[f] = c;
            opts[f] = o;
        }
    }
};
static Vec cover(const Problem &q, const Vec &init) {
    const auto &ts = q.ts;
    const int M = q.M, N = ts.size();
    static const Prices tab;
    const auto &av = tab.av;
    const auto &score = tab.score;
    const auto &opts = tab.opts;
    int H = (256 + M) * L, Q = H + P, U = Q + (256 + M) * P;
    vector<vector<Use>> use(U);
    vector<int> keys, st(U), state(N), first(N);
    for (int j = 0; j < N; j++) {
        const auto &t = ts[j];
        for (int i = 0; i < 6; i++) {
            int v = t.end[i / 3], w = t.end[1 - i / 3], p = t.pair[i % 3], u = Q + v * P + p;
            use[w * L + t.lit[i % 3]].push_back({j, 1 << i});
            use[u].push_back({j, 1 << (i + 6)});
            if (i < 3)
                use[H + p].push_back({j, 9 << (i + 12)});
            if (use[u].size() == 1)
                first[j] |= 1 << i;
        }
    }
    Sol start(q);
    for (int j = 0; j < N; j++)
        start.add(j, init[j]);
    const int T = 600;
    mt19937 rng(40);
    auto R = [&]() { return rng() / 4294967296.; };
    int paid = 0;
    for (int u = 0; u < U; ++u)
        if (!use[u].empty()) {
            if (use[u].size() >= 2)
                keys.push_back(u);
            int freq = (u < H ? start.singles[u] : u < Q ? start.demand[u - H] : start.pairs[u - Q]);
            if (freq >= (u < 256 * L ? 2 : u < Q ? 1 : 2)) {
                ++paid;
                st[u] = 1;
                for (auto [j, b] : use[u])
                    state[j] |= b;
            }
        }
    auto price = [&](int j, int f) {
        return int(score[f]) + __builtin_popcount(first[j] & (f >> 6) & ~(av[f & 63] | (f >> 12)));
    };
    int energy = paid + N - M;
    for (int j = 0; j < N; j++)
        energy += price(j, state[j]);
    auto decode = [&]() {
        Sol s(q);
        vector<int> ord(N);
        iota(ord.begin(), ord.end(), 0);
        shuffle(ord.begin(), ord.end(), rng);
        for (int j : ord) {
            int best = 1e9, a = -1;
            auto &t = ts[j];
            for (int v = opts[state[j]]; v; v &= v - 1) {
                int c = __builtin_ctz(v), w = 0;
                if (c < 6)
                    w = s.mod_pair(t.end[c / 3], t.pair[c % 3]) + s.mod_single(t.end[1 - c / 3], t.lit[c % 3]);
                else
                    w = s.mod_pair(t.end[0], t.pair[(c - 6) / 2]) +
                        s.mod_pair(t.end[1], t.pair[((c - 6) / 2 + 1 + c % 2) % 3]);
                int cost = w * 1024 + int(rng() & 1023);
                if (cost < best)
                    a = c, best = cost;
            }
            s.add(j, a);
        }
        return s.assign;
    };
    // Periodic decoding gives tie-breaks a consistent random stream.
    decode();
    int best = energy;
    vector<int> bestState = state;
    for (int i = 0; i < T; i++) {
        shuffle(keys.begin(), keys.end(), rng);
        double t = .215 * pow(.25, i / double(T));
        double W[3][12];
        for (int u = 0; u < 3; u++)
            for (int a = 0; a < 12; a++)
                W[u][a] = 1. / (1 + exp((a + (u == 0 ? .09 : u == 1 ? .01 : .05)) / t));
        for (int u : keys) {
            int d = 1 - 2 * st[u];
            for (auto [j, b] : use[u]) {
                int a = state[j];
                d += price(j, a ^ b) - price(j, a);
            }
            int k = u < 256 * L ? 0 : u < Q ? 1 : 2;
            if (d < 0 || (d < 12 && R() < (d == 0 && st[u] ? 1. - W[k][0] : W[k][d]))) {
                st[u] ^= 1;
                energy += d;
                for (auto [j, b] : use[u])
                    state[j] ^= b;
            }
        }
        if (energy < best) {
            best = energy;
            bestState = state;
            if (i % 12 == 0)
                decode();
        }
    }
    state.swap(bestState);
    return decode();
}

static Vec solve(const Problem &q, bool fast, bool verbose) {
    Vec plan = pack(q, fast);
    auto log = [&](const char *stage, const Vec &v) {
        Sol s(q);
        for (int j = 0; j < s.N; j++)
            s.add(j, v[j]);
        if (verbose)
            Abc_Print(1, "cubesyn %-10s  product cost %d   local labels %d   global pairs %d\n", stage, s.cost(),
                      s.n1 + s.n2, s.ng);
        return s.cost();
    };
    log("initial", plan);
    plan = Move(q, 121).go(plan, fast ? 18 : 95);
    if (fast)
        return plan;
    plan = Move(q, 423).go(plan, 1200);
    int cost = log("regrouped", plan);
    Vec alt = cover(q, plan);
    alt = Move(q, 50).go(alt, 330);
    return log("cover", alt) <= cost ? alt : plan;
}
struct Table {
    Problem q;
    vector<Vec> controls;
    Vec data;
    bool init(const Matrix &rows, int bits) {
        q.M = rows.size();
        int na = 1 << bits;
        controls.resize(na);
        for (int a = 0; a < na; a++) {
            Vec common;
            for (auto &row : rows)
                if (!row[a].empty()) {
                    if (common.empty())
                        common = row[a];
                    else {
                        Vec tmp;
                        set_intersection(common.begin(), common.end(), row[a].begin(), row[a].end(),
                                         back_inserter(tmp));
                        common.swap(tmp);
                    }
                    if (common.size() < 3)
                        return false;
                }
            if (!common.empty())
                common.resize(3);
            controls[a] = common;
        }
        set<int> vars;
        for (int o = 0; o < q.M; o++)
            for (int a = 0; a < na; a++) {
                const auto &term = rows[o][a];
                if (term.empty())
                    continue;
                Clause t = {};
                t.end[0] = a;
                t.end[1] = 256 + o;
                auto &c = controls[a];
                int *end = set_difference(term.begin(), term.end(), c.begin(), c.end(), t.lit);
                if (end != t.lit + 3)
                    return false;
                for (int x : t.lit)
                    vars.insert(x / 2);
                q.ts.push_back(t);
            }
        if (q.ts.empty() || vars.size() > L / 2)
            return false;
        data.assign(vars.begin(), vars.end());
        for (auto &t : q.ts) {
            for (int &x : t.lit)
                x = 2 * (lower_bound(data.begin(), data.end(), x / 2) - data.begin()) + (x & 1);
            for (int j = 0; j < 3; j++)
                t.pair[j] = Sol::key(t.lit[(j + 1) % 3], t.lit[(j + 2) % 3]);
        }
        return true;
    }
};
// A single-level, on-set SOP can expose the whole address table in one pass.
// Reject ambiguous rows, off-sets and non-PI fanins. Never expand don't cares.
// A private instance belongs to the current call only, including in structsyn.
struct SopPlan {
    Options op;
    Matrix rows;
    Table table;

    bool read(Abc_Ntk_t *n, const Options &args, bool fixedWidth, bool fixedOffset) {
        if (!n || !Abc_NtkIsSopLogic(n) || Abc_NtkBoxNum(n) || !Abc_NtkPoNum(n) ||
            Abc_NtkPoNum(n) > 256 || Abc_NtkPiNum(n) < 7 ||
            Abc_NtkNodeNum(n) > Abc_NtkPoNum(n) || Abc_NtkObjNumMax(n) > 1000000)
            return false;
        int ni = Abc_NtkPiNum(n), no = Abc_NtkPoNum(n), i, j, width = 0;
        Vec pi(Abc_NtkObjNumMax(n), -1), common;
        Abc_Obj_t *obj, *pin;
        Abc_NtkForEachPi(n, obj, i) pi[Abc_ObjId(obj)] = i;
        vector<pair<int,Vec>> cubes;
        Abc_NtkForEachPo(n, obj, i) {
            if (Abc_ObjFaninNum(obj) != 1 || Abc_ObjFaninC0(obj)) return false;
            Abc_Obj_t *driver = Abc_ObjFanin0(obj);
            if (!Abc_ObjIsNode(driver) || !driver->pData) return false;
            char *sop = (char *)driver->pData, *cube;
            int count = Abc_ObjFaninNum(driver);
            if (!count && Abc_SopIsConst0(sop)) continue;
            if (count < 7 || count > ni || Abc_SopIsComplement(sop)) return false;
            Vec ids;
            Abc_ObjForEachFanin(driver, pin, j) {
                if (!Abc_ObjIsPi(pin)) return false;
                ids.push_back(pi[Abc_ObjId(pin)]);
            }
            Vec sorted = ids;
            sort(sorted.begin(), sorted.end());
            if (sorted.front() < 0 || adjacent_find(sorted.begin(), sorted.end()) != sorted.end()) return false;
            Abc_SopForEachCube(sop, count, cube) {
                if (cube[count+1] != '1' || cubes.size() >= 65536) return false;
                Vec term;
                for (int b=0; b<count; ++b) {
                    if (cube[b]=='-') continue;
                    if ((cube[b]!='0' && cube[b]!='1') || term.size()>=14) return false;
                    term.push_back(2*ids[b]+(cube[b]=='1'));
                }
                sort(term.begin(),term.end());
                if (cubes.empty()) {
                    width = int(term.size()) - 6;
                    if (width<1 || width>8 || (fixedWidth && args.k!=width)) return false;
                    for (int x:term) common.push_back(x/2);
                } else {
                    if (int(term.size())!=width+6) return false;
                    common.erase(remove_if(common.begin(),common.end(),[&](int x){
                        auto p=lower_bound(term.begin(),term.end(),2*x);
                        return p==term.end() || *p/2!=x;
                    }),common.end());
                    if (int(common.size())<width) return false;
                }
                cubes.emplace_back(i,move(term));
            }
        }
        if (cubes.empty() || args.off>ni-width) return false;
        op=args;
        op.k=width;
        if (!fixedOffset && int(common.size())==width)
            op.addr=common;
        else
            for (int i=0;i<width;i++) op.addr.push_back(args.off+i);
        rows.assign(no,vector<Vec>(1<<width));
        for (auto &entry:cubes) {
            int address=0;
            Vec literals;
            auto &term=entry.second;
            for (int x:term)
                if (binary_search(op.addr.begin(),op.addr.end(),x/2))
                    address=(address<<1)|(x&1);
                else literals.push_back(x);
            if (literals.size()!=6) return false;
            Vec &dest=rows[entry.first][address];
            if (!dest.empty() && dest!=literals) return false;
            dest.swap(literals);
        }
        return table.init(rows,width);
    }
};


class Builder {
    Graph g;
    Vec depth;
    int And(int x, int y) {
        int l = Gia_ManHashAnd(g.get(), x, y);
        if ((l >> 1) == int(depth.size()))
            depth.push_back(1 + max(depth[x >> 1], depth[y >> 1]));
        return l;
    }
    int fold(const Vec &vals, bool isOr = false) {
        if (vals.empty())
            return isOr ? 0 : 1;
        priority_queue<Pair, vector<Pair>, greater<Pair>> heap;
        for (int x : vals)
            heap.push({depth[x >> 1], x});
        while (heap.size() > 1) {
            int x = heap.top().second;
            heap.pop();
            int y = heap.top().second;
            heap.pop();
            int z = And(x ^ int(isOr), y ^ int(isOr)) ^ int(isOr);
            heap.push({depth[z >> 1], z});
        }
        return heap.top().second;
    }
    static int lit(int x) { return 2 + (x ^ 1); }
    Vec decode(const Table &t, const Options &op) {
        // Share the lower-bit decoder and the control product before
        // intersecting with the upper half of the address.
        auto half = [&](int offset, int width) {
            Vec levels;
            for (int k = 0; k < (1 << width); k++) {
                Vec in;
                for (int j = 0; j < width; j++)
                    in.push_back(lit(2 * (op.bit(offset + j)) + ((k >> (width - 1 - j)) & 1)));
                levels.push_back(fold(in));
            }
            return levels;
        };
        int low = op.k / 2;
        Vec lo = half(op.k - low, low), hi = half(0, op.k - low);
        set<Vec> todo(t.controls.begin(), t.controls.end());
        todo.erase(Vec{});
        map<Vec, int> control;
        while (!todo.empty()) {
            map<Pair, int> count;
            for (auto &c : todo)
                for (int i = 0; i < 3; i++)
                    for (int j = 0; j < i; j++)
                        ++count[{c[j], c[i]}];
            auto best =
                max_element(count.begin(), count.end(), [](auto &a, auto &b) { return a.second < b.second; });
            auto [x, y] = best->first;
            int p = And(lit(x), lit(y));
            for (auto it = todo.begin(); it != todo.end();) {
                auto &c = *it;
                if (!binary_search(c.begin(), c.end(), x) || !binary_search(c.begin(), c.end(), y)) {
                    ++it;
                    continue;
                }
                control[c] = And(p, lit(c[0] + c[1] + c[2] - x - y));
                it = todo.erase(it);
            }
        }
        Vec enable(1 << op.k);
        for (int a = 0; a < int(enable.size()); a++)
            if (!t.controls[a].empty())
                enable[a] = And(hi[a >> low], And(lo[a % lo.size()], control.at(t.controls[a])));
        return enable;
    }

  public:
    Graph build(int ni, const Table &t, const Vec &plan, const Options &op) {
        g.reset(Gia_ManStart(ni + int(t.q.ts.size()) * 3 + 2048));
        for (int i = 0; i < ni; i++)
            Gia_ManAppendCi(g.get());
        Gia_ManHashAlloc(g.get());
        depth.assign(ni + 1, 0);
        Vec enable = decode(t, op);
        Sol s(t.q);
        for (int i = 0; i < s.N; i++)
            s.add(i, plan[i]);
        auto data = [&](int x) { return lit(t.data[x / 2] * 2 + (x & 1)); };
        Vec global(P);
        for (int p = 0; p < P; p++)
            if (s.demand[p])
                global[p] = And(data(p / L), data(p % L));
        // Keys -1, x and L+p denote the root, singletons and pairs.
        auto split = [&](int v, int key) -> Pair {
            if (key < L)
                return {-1, data(key)};
            int p = key - L;
            if (global[p])
                return {-1, global[p]};
            int x = p / L, y = p % L;
            if (!s.singles[v * L + x])
                swap(x, y);
            return {x, data(y)};
        };
        vector<map<int, int>> addr(enable.size());
        for (int a = 0; a < int(enable.size()); a++) {
            auto &local = addr[a];
            local[-1] = enable[a];
            for (int x = 0; x < L; x++)
                if (s.singles[a * L + x])
                    local[x] = And(enable[a], data(x));
            for (int p = 0; p < P; p++)
                if (s.pairs[a * P + p]) {
                    auto [base, y] = split(a, L + p);
                    local[L + p] = And(local.at(base), y);
                }
        }
        vector<map<int, Vec>> groups(s.M);
        for (int j = 0; j < s.N; j++) {
            const Clause &e = s.ts[j];
            int c = plan[j], a = e.end[0], o = e.end[1] - 256;
            int left, right;
            if (c < 3) {
                left = L + e.pair[c];
                right = e.lit[c];
            } else if (c < 6) {
                left = e.lit[c - 3];
                right = L + e.pair[c - 3];
            } else {
                int i = (c - 6) / 2;
                left = L + e.pair[i];
                right = L + e.pair[(i + 1 + c % 2) % 3];
            }
            groups[o][right].push_back(addr[a].at(left));
        }
        Vec outputs;
        for (int o = 0; o < s.M; o++) {
            auto &m = groups[o];
            for (int pass = 1; pass >= 0; --pass) {
                for (auto &kv : m) {
                    int key = kv.first;
                    if (key < 0 || (key >= L) != pass)
                        continue;
                    auto [parent, y] = split(o + 256, key);
                    m[parent].push_back(And(y, fold(kv.second, true)));
                }
            }
            outputs.push_back(fold(m[-1], true));
        }
        Gia_ManHashStop(g.get());
        for (int x : outputs)
            Gia_ManAppendCo(g.get(), x);
        return Graph(Gia_ManCleanup(g.get()));
    }
};
static Network convert(Gia_Man_t *g, Abc_Ntk_t *base) {
    Aig_Man_t *a = Gia_ManToAig(g, 0);
    if (!a)
        return {};
    Network ntk(base ? Abc_NtkFromDar(base, a) : Abc_NtkFromAigPhase(a));
    Aig_ManStop(a);
    if (ntk && !ntk->pName)
        ntk->pName = Abc_UtilStrsav(g->pName);
    return ntk;
}
// This runs on a private network. It never executes shell commands,
// updates the current frame or touches the original graph.
static bool polish(Network &ntk) {
    auto dc = [&]() {
        ntk.reset(Abc_NtkDC2(ntk.get(), 0, 0, 1, 0, 0));
        return bool(ntk);
    };
    auto balance = [&]() {
        ntk.reset(Abc_NtkBalance(ntk.get(), 0, 0, 1));
        return bool(ntk);
    };
    return dc() && balance() && dc() && Abc_NtkRewrite(ntk.get(), 1, 0, 0, 0, 0) > 0 &&
           Abc_NtkRefactor(ntk.get(), 10, 1, 16, 1, 0, 0, 0) > 0 &&
           Abc_NtkRewrite(ntk.get(), 1, 1, 0, 0, 0) > 0 && balance() && dc() && balance();
}
static bool proved(Gia_Man_t *raw, Gia_Man_t *simplified) {
    Graph m(Gia_ManMiter(raw, simplified, 0, 1, 0, 0, 0));
    if (!m || Gia_ManPoNum(m.get()) != 2 * Gia_ManPoNum(raw))
        return false;
    Cec_ParCec_t pars;
    Cec_ManCecSetDefaultParams(&pars);
    pars.fSilent = 1;
    pars.nBTLimit = 500000;
    Cec_ParLimit_t limits = {};
    limits.TimeToStop = Abc_Clock() + 30 * CLOCKS_PER_SEC;
    return Cec_ManVerifyWithLimits(m.get(), &pars, &limits, nullptr) == 1;
}
static int optimize(Abc_Frame_t *f, Abc_Ntk_t *base, Gia_Man_t *src,
                    const Options &op, SopPlan *prepared, Network &result) {
    const bool useGia = !base;
    auto unchanged = [&](const char *why) {
        if (op.verbose)
            Abc_Print(1, "cubesyn unchanged (%s)\n", why);
        return 0;
    };
    int ni = Gia_ManPiNum(src), no = Gia_ManPoNum(src);
    if (op.off > ni - op.k || ni < op.k + 6 || no > 256 || Gia_ManObjNum(src) > 1000000)
        return unchanged("address or graph size outside supported range");
    Matrix extracted, check;
    Table decoded;
    const Matrix &rows=prepared ? prepared->rows : extracted;
    const Table &t=prepared ? prepared->table : decoded;
    if (!prepared) {
        abctime start=Abc_Clock();
        if (!extract(src, op, extracted) || !decoded.init(extracted, op.k))
            return unchanged("no matching control and data cubes");
        if (op.verbose) Abc_Print(1,"cubesyn extract AIG %.6f s\n",double(Abc_Clock()-start)/CLOCKS_PER_SEC);
    }
    int before = Gia_ManAndNum(src), lev = Gia_ManLevelNum(src);
    if (op.verbose)
        Abc_Print(1, "cubesyn %d addresses, %d outputs, %d terms, %d data PIs\n", 1 << op.k, no,
                  int(t.q.ts.size()), int(t.data.size()));
    auto plan = solve(t.q, op.fast, op.verbose);
    Graph raw = Builder().build(ni, t, plan, op);
    if (!plain(raw.get()) || Gia_ManPiNum(raw.get()) != ni || Gia_ManPoNum(raw.get()) != no ||
        !extract(raw.get(), op, check) || rows != check)
        return unchanged("rebuilt cofactor check failed");
    raw->pName = Abc_UtilStrsav(src->pName);
    raw->pSpec = Abc_UtilStrsav(src->pSpec);
    if (op.verbose)
        Abc_Print(1, "cubesyn exact cofactors verified, rebuilt AND %d lev %d\n", Gia_ManAndNum(raw.get()),
                  Gia_ManLevelNum(raw.get()));
    Graph winner;
    Network net;
    Pair best = {before, 0};
    auto consider = [&](Network trial, bool cleaned) {
        if (!trial || !Abc_NtkDoCheck(trial.get()) || Abc_NtkPiNum(trial.get()) != ni ||
            Abc_NtkPoNum(trial.get()) != no)
            return;
        if (base) {
            for (int i = 0; i < ni; i++)
                if (strcmp(Abc_ObjName(Abc_NtkPi(base, i)), Abc_ObjName(Abc_NtkPi(trial.get(), i))))
                    return;
            for (int i = 0; i < no; i++)
                if (strcmp(Abc_ObjName(Abc_NtkPo(base, i)), Abc_ObjName(Abc_NtkPo(trial.get(), i))))
                    return;
        }
        Graph cand(Abc_NtkStrashToGia(trial.get()));
        if (!plain(cand.get()) || Gia_ManPiNum(cand.get()) != ni || Gia_ManPoNum(cand.get()) != no)
            return;
        Pair cost = {Gia_ManAndNum(cand.get()), Gia_ManLevelNum(cand.get())};
        if (cost.first >= before || cost >= best || cost.second > op.limit)
            return;
        if (!(extract(cand.get(), op, check) && check == rows) && !proved(raw.get(), cand.get()))
            return;
        if (op.verbose)
            Abc_Print(1, "cubesyn verified %s  AND %d  lev %d\n", cleaned ? "cleanup" : "conversion", cost.first,
                      cost.second);
        winner = std::move(cand);
        net = std::move(trial);
        best = cost;
    };
    consider(convert(raw.get(), base), false);
    if (op.polish) {
        auto trial = convert(raw.get(), base);
        if (trial && polish(trial))
            consider(std::move(trial), true);
    }
    if (!winner)
        return unchanged("no verified reduction within depth bound");
    if (useGia) {
        ABC_FREE(winner->pName);
        ABC_FREE(winner->pSpec);
        winner->pName = Abc_UtilStrsav(src->pName);
        winner->pSpec = Abc_UtilStrsav(src->pSpec);
        if (src->vNamesIn)
            winner->vNamesIn = Vec_PtrDupStr(src->vNamesIn);
        if (src->vNamesOut)
            winner->vNamesOut = Vec_PtrDupStr(src->vNamesOut);
        Abc_FrameUpdateGia(f, winner.release());
    } else
        result = move(net);
    Abc_Print(1, "cubesyn verified  AND %d -> %d  lev %d -> %d\n", before, best.first, lev, best.second);
    return 0;
}

static int command(Abc_Frame_t *f, int argc, char **argv) {
    const bool useGia = argv[0][0] == '&';
    Options op;
    bool fixedWidth=false, fixedOffset=false;
    auto help = [&](int rc) {
        Abc_Print(1, "usage: %s [-K bits] [-A offset] [-D levels] [-fpvh]\n", argv[0]);
        Abc_Print(1, "       factor multi-output addressed cubes on %s\n",
                  useGia ? "a plain combinational GIA" : "a flat SOP (auto address) or strashed AIG");
        Abc_Print(1, "       each address selects a common three-literal control and three data literals per "
                     "active output\n");
        Abc_Print(1, "  -K   address width, 1..8 [SOP auto, AIG 8]\n  -A   force contiguous address at this PI [AIG 0]\n");
        Abc_Print(1, "  -D   maximum accepted AIG depth [unlimited]\n  -f   fast search\n  -p   skip ABC "
                     "cleanup\n  -v   verbose\n");
        return rc;
    };
    Extra_UtilGetoptReset();
    int c;
    while ((c = Extra_UtilGetopt(argc, argv, "K:A:D:fpvh")) != EOF) {
        if (c == 'h')
            return help(0);
        if (c == 'f')
            op.fast = !op.fast;
        else if (c == 'p')
            op.polish = !op.polish;
        else if (c == 'v')
            op.verbose = !op.verbose;
        else if (c == 'K' || c == 'A' || c == 'D') {
            if (!globalUtilOptarg || !*globalUtilOptarg)
                return help(1);
            char *end = nullptr;
            long n = strtol(globalUtilOptarg, &end, 10);
            if (*end || n < 0 || n > INT_MAX || (c == 'K' && (n < 1 || n > 8)))
                return help(1);
            fixedWidth |= c=='K';
            fixedOffset |= c=='A';
            (c == 'K' ? op.k : c == 'A' ? op.off : op.limit) = int(n);
        } else
            return help(1);
    }
    if (globalUtilOptind != argc)
        return help(1);
    Graph input;
    Network strashed;
    unique_ptr<SopPlan> sop;
    Abc_Ntk_t *base = nullptr;
    if (!useGia) {
        base = Abc_FrameReadNtk(f);
        if (!base || (!Abc_NtkIsStrash(base) && !Abc_NtkIsSopLogic(base)) || Abc_NtkBoxNum(base) || Abc_NtkCiNum(base) != Abc_NtkPiNum(base) ||
            Abc_NtkCoNum(base) != Abc_NtkPoNum(base) || base->nBarBufs || base->nBarBufs2 || base->nConstrs ||
            base->pExdc || base->pExcare || (Abc_NtkIsStrash(base) && Abc_NtkGetChoiceNum(base))) {
            Abc_Print(-1, "cubesyn requires a flat combinational AIG or SOP.\n");
            return 1;
        }
        if (Abc_NtkIsSopLogic(base)) {
            abctime start=Abc_Clock();
            sop.reset(new SopPlan);
            if (!sop->read(base,op,fixedWidth,fixedOffset)) sop.reset();
            if (op.verbose) Abc_Print(1,"cubesyn extract %s %.6f s\n",sop?"SOP":"SOP-miss",
                                      double(Abc_Clock()-start)/CLOCKS_PER_SEC);
            Network copy(Abc_NtkDup(base));
            Abc_NtkCleanCopy(base);
            if (!copy) return 1;
            strashed.reset(Abc_NtkStrash(copy.get(),0,1,0));
            if (!strashed) return 1;
            base=strashed.get();
        }
        input.reset(Abc_NtkStrashToGia(base));
    }
    Gia_Man_t *src = useGia ? Abc_FrameReadGia(f) : input.get();
    if (!plain(src)) {
        Abc_Print(-1, "cubesyn requires a plain combinational AIG without choices or constraints.\n");
        return 1;
    }
    Network result;
    const Options &options = sop ? sop->op : op;
    int rc=optimize(f,base,src,options,sop.get(),result);
    if (result) Abc_FrameReplaceCurrentNetwork(f,result.release());
    else if (strashed) Abc_FrameReplaceCurrentNetwork(f,strashed.release());
    return rc;
}
} // namespace CubeSyn

// Pass the actual SOP table, not its filename, across the strash boundary.
void * Abc_CubeSynPrepare(Abc_Ntk_t *n, int *bits, int *terms) {
    std::unique_ptr<CubeSyn::SopPlan> p(new CubeSyn::SopPlan);
    if (!p->read(n,CubeSyn::Options{},false,false)) return nullptr;
    *bits=p->op.k;
    *terms=int(p->table.q.ts.size());
    return p.release();
}
void Abc_CubeSynRelease(void *obj) {
    delete static_cast<CubeSyn::SopPlan *>(obj);
}
Abc_Ntk_t * Abc_CubeSynApply(void *obj,Abc_Ntk_t *base,int fast,int limit,int verbose) {
    auto *p=static_cast<CubeSyn::SopPlan *>(obj);
    if (!p || !base || !Abc_NtkIsStrash(base)) return nullptr;
    CubeSyn::Network copy(Abc_NtkDup(base));
    Abc_NtkCleanCopy(base);
    if (!copy) return nullptr;
    CubeSyn::Graph src(Abc_NtkStrashToGia(copy.get()));
    if (!CubeSyn::plain(src.get())) return nullptr;
    p->op.fast=fast;
    p->op.limit=limit;
    p->op.verbose=verbose;
    CubeSyn::Network result;
    CubeSyn::optimize(nullptr,copy.get(),src.get(),p->op,p,result);
    return result ? result.release() : copy.release();
}

// Reuse the exact same six-literal cofactor and row intersection checks
// as synthesis. Only contiguous address prefixes are inferred here.
int Gia_CubeSynProbe(Gia_Man_t *g, int *pnBits) {
    *pnBits = 0;
    if (!CubeSyn::plain(g) || Gia_ManPoNum(g) > 256 || Gia_ManObjNum(g) > 1000000)
        return 0;
    CubeSyn::Options op;
    for (op.k = std::min(8, Gia_ManPiNum(g) - 6); op.k >= 1; --op.k) {
        CubeSyn::Matrix rows;
        CubeSyn::Table t;
        if (CubeSyn::extract(g, op, rows) && t.init(rows, op.k)) {
            *pnBits = op.k;
            return int(t.q.ts.size());
        }
    }
    return 0;
}

int Abc_CommandCubeSyn(Abc_Frame_t *f, int argc, char **argv) {
    return CubeSyn::command(f, argc, argv);
}
ABC_NAMESPACE_IMPL_END
