/**CFile****************************************************************
  FileName    [giaXorWinSparse.cpp]
  Synopsis    [Adaptive transposed XOR synthesis for odd-weight columns.]
  Description [A color is the difference of two odd masks. One even
   helper can be reused for all edges of that color. A proposed set of
   colors must admit an acyclic derivation; connectivity alone does not
   suffice. The returned straight-line program is checked over GF(2).]
***********************************************************************/
#include <algorithm>
#include <array>
#include <climits>
#include <cmath>
#include <numeric>
#include <queue>
#include <random>
#include <utility>
#include <vector>
#include "giaXorWin.h"

ABC_NAMESPACE_IMPL_START
namespace SparseXor {
using namespace std;
using Vec = vector<int>;
constexpr int MaxTerms = 1024;
struct Pair {
    int a, b;
};
struct Program {
    vector<Pair> gates;
    Vec taps;
    int level = 0;
    bool betterThan(const Program &q) const {
        return q.taps.empty() || gates.size() < q.gates.size() ||
               (gates.size() == q.gates.size() && level < q.level);
    }
    // Each output inserts its column bit at the selected tap. Propagate
    // backwards to verify the exact contribution of every input.
    bool check(const unsigned *cols, int n, int w) const {
        if (int(taps.size()) != w)
            return false;
        vector<unsigned> used(n + gates.size());
        for (int i = 0; i < w; i++) {
            if (taps[i] == -1)
                continue;
            if (taps[i] < 0 || taps[i] >= int(used.size()))
                return false;
            used[taps[i]] ^= 1u << i;
        }
        for (int j = int(gates.size()) - 1; j >= 0; --j) {
            auto [a, b] = gates[j];
            if (a < 0 || b < 0 || a >= n + j || b >= n + j)
                return false;
            used[a] ^= used[n + j];
            used[b] ^= used[n + j];
        }
        return equal(cols, cols + n, used.begin());
    }
};
// Reverse the derivation. A source with many fanouts becomes an XOR
// reduction. Merge the earliest available values first to limit depth.
static Program transpose(int width, const Vec &order, const vector<Pair> &def, const Vec &inputId) {
    vector<Vec> accum(def.size());
    for (int i = 0; i < int(inputId.size()); i++)
        accum[inputId[i]].push_back(i);
    Vec dep(inputId.size(), 0);
    Program prog;
    prog.taps.assign(width, -1);
    auto join = [&](int x, int y) {
        int k = dep.size();
        dep.push_back(1 + max(dep[x], dep[y]));
        prog.gates.push_back({x, y});
        return k;
    };
    for (auto it = order.rbegin(); it != order.rend(); it++) {
        int i = *it;
        auto &s = accum[i];
        if (s.empty())
            continue;
        if (s.size() > 32) {
            priority_queue<pair<int, int>, vector<pair<int, int>>, greater<pair<int, int>>> heap;
            for (int x : s)
                heap.push({dep[x], x});
            while (heap.size() > 1) {
                int x = heap.top().second;
                heap.pop();
                int y = heap.top().second;
                heap.pop();
                int z = join(x, y);
                heap.push({dep[z], z});
            }
            s.assign(1, heap.top().second);
        } else {
            auto pop = [&]() {
                auto r = min_element(s.begin(), s.end(), [&](int a, int b) { return dep[a] < dep[b]; });
                int x = *r;
                s.erase(r);
                return x;
            };
            while (s.size() > 1) {
                int x = pop(), y = pop();
                s.push_back(join(x, y));
            }
        }
        if (i < width)
            prog.taps[i] = s[0];
        else {
            auto [a, b] = def[i];
            accum[a].push_back(s[0]);
            accum[b].push_back(s[0]);
        }
    }
    prog.level = 2 * (*max_element(dep.begin(), dep.end()));
    return prog;
}

struct Node {
    int f, a, b, dep;
};
struct Group {
    int m, lo, hi;
};
// Rank differences by immediate and future reach, biased toward short
// derivations. Close all newly reachable odd targets after each choice.
static Program greedy(int width, const Vec &inputs, const Vec &terms, int seed, Vec &helpers) {
    int N = terms.size(), R = 1 << width;
    vector<int> idx(R, -1);
    for (int i = 0; i < N; i++)
        idx[terms[i]] = i;
    vector<pair<int, Pair>> tuples;
    for (int i = 0; i < N; i++)
        for (int j = 0; j < i; j++)
            tuples.push_back({terms[i] ^ terms[j], {i, j}});
    sort(tuples.begin(), tuples.end(), [](const auto &a, const auto &b) { return a.first < b.first; });
    vector<Group> groups;
    vector<Pair> edges;
    for (auto [m, e] : tuples) {
        if (groups.empty() || groups.back().m != m)
            groups.push_back({m, (int)edges.size(), (int)edges.size()});
        groups.back().hi++;
        edges.push_back(e);
    }
    // If one pair forms the helper, at least a second pair is needed to make progress.
    groups.erase(remove_if(groups.begin(), groups.end(), [](Group g) { return g.hi - g.lo < 2; }), groups.end());
    vector<Node> base;
    for (int i = 0; i < width; i++)
        base.push_back({1 << i, -1, -1, 0});
    mt19937 g(seed + 680);
    auto rnd = [&]() { return g() / 4294967296.; };
    double future = 0.15 + 0.77 * rnd(), rndRate = rnd() * .85, dpen = .05 + .35 * rnd();
    int helperMode = seed % 4;
    vector<int> id(N, -1);
    vector<Node> nodes = base;
    for (int i = 0; i < width; i++)
        id[i] = i;
    int remain = N - width;
    vector<int> evens;
    auto make = [&](int a, int b) {
        int v = nodes[a].f ^ nodes[b].f;
        nodes.push_back({v, a, b, max(nodes[a].dep, nodes[b].dep) + 1});
        return (int)nodes.size() - 1;
    };
    auto expand = [&](int root, int dest, int hv) {
        id[dest] = make(id[root], hv);
        remain--;
    };
    while (remain) {
        int aa = -1, bb = -1;
        double score = -1e30;
        for (auto [m, lo, hi] : groups) {
            int u = -1, v = -1, ql = 0, nr = 0, h = INT_MAX;
            for (int k = lo; k < hi; k++) {
                auto [i, j] = edges[k];
                int a = id[i], b = id[j];
                if (a == -1 && b == -1)
                    nr++;
                else if (a == -1 || b == -1)
                    ql++;
                else {
                    int depth = max(nodes[a].dep, nodes[b].dep);
                    if (depth < h) {
                        u = a;
                        v = b;
                        h = depth;
                    }
                }
            }
            if (!ql || u < 0)
                continue;
            double value = ql + nr * future - dpen * h + (u < width && v < width ? .25 : 0.) + rndRate * rnd();
            if (value > score)
                aa = u, bb = v, score = value;
        }
        if (aa < 0) {
            // Use a temporary odd intermediate that bridges two unused coordinates.
            int mi = INT_MAX, X = -1, Y = -1;
            for (int i = width; i < N; i++)
                if (id[i] < 0)
                    for (int j = 0; j < N; j++)
                        if (id[j] >= 0) {
                            int ds = __builtin_popcount(terms[i] ^ terms[j]) * 12 + nodes[id[j]].dep;
                            if (ds < mi)
                                mi = ds, X = i, Y = j;
                        }
            if (X < 0 || Y < 0)
                return {};
            int mask = terms[X] ^ terms[Y], v = id[Y];
            while (mask) {
                int a = __builtin_ctz(mask);
                mask &= mask - 1;
                int b = __builtin_ctz(mask);
                mask &= mask - 1;
                v = make(v, make(a, b));
            }
            id[X] = v;
            remain--;
            continue;
        }
        int h = make(aa, bb);
        evens.push_back(h);
        if (helperMode == 0) {
            vector<pair<int, int>> additions;
            for (int i = 0; i < N; i++)
                if (id[i] < 0) {
                    int k = idx[terms[i] ^ nodes[h].f];
                    if (k >= 0 && id[k] >= 0)
                        additions.push_back({k, i});
                }
            for (auto [j, i] : additions)
                expand(j, i, h);
        }
        // Color closure. Choose a short derivation for each new vector.
        while (true) {
            bool changed = false;
            for (int i = width; i < N; i++)
                if (id[i] < 0) {
                    int cost = 10000, x = -1, e = -1;
                    for (int hv : evens) {
                        int j = idx[terms[i] ^ nodes[hv].f];
                        if (j < 0 || id[j] < 0)
                            continue;
                        int z = max(nodes[id[j]].dep, nodes[hv].dep);
                        if (z < cost)
                            x = j, e = hv, cost = z;
                    }
                    if (x >= 0)
                        expand(x, i, e), changed = true;
                }
            if (!changed)
                break;
        }
    }

    Vec order(nodes.size()), taps;
    iota(order.begin(), order.end(), 0);
    vector<Pair> def;
    for (auto &node : nodes) {
        def.push_back({node.a, node.b});
        if (!__builtin_parity(node.f))
            helpers.push_back(node.f);
    }
    for (int mask : inputs)
        taps.push_back(id[idx[mask]]);
    return transpose(width, order, def, taps);
}
struct DSU {
    int a[MaxTerms], n;
    DSU(int N) : n(N) { fill(a, a + N, -1); }
    int get(int x) { return a[x] < 0 ? x : a[x] = get(a[x]); }
    bool join(int x, int y) {
        x = get(x);
        y = get(y);
        if (x == y)
            return false;
        if (a[x] > a[y])
            swap(x, y);
        a[x] += a[y];
        a[y] = x;
        n--;
        return true;
    }
};
struct Color {
    int mask;
    vector<Pair> es;
};
// Try reconnecting the target graph with fewer distinct differences.
// Incident lists and color IDs stay fixed across both restart phases.
class Reconnect {
    int w, N;
    vector<Color> G;
    vector<Vec> incident;
    Vec idx, inputId;

  public:
    Reconnect(int width, const Vec &inputs, const Vec &v) : w(width), N(v.size()), incident(N), idx(1 << w, -1) {
        for (int i = 0; i < N; i++)
            for (int j = 0; j < i; j++) {
                int c = v[i] ^ v[j];
                if (idx[c] < 0) {
                    idx[c] = G.size();
                    G.push_back({c, {}});
                }
                G[idx[c]].es.push_back({i, j});
            }

        for (int i = 0; i < (int)G.size(); i++)
            if (G[i].es.size() >= 2) {

                for (auto [a, b] : G[i].es)
                    incident[a].push_back(i), incident[b].push_back(i);
            }
        for (int i = 0; i < N; i++)
            idx[v[i]] = i;

        for (int mask : inputs)
            inputId.push_back(idx[mask]);
    }
    void run(Vec &helpers, int seed, int T, int maxdepth, Program &winner) {
        mt19937 rng(seed);
        auto R = [&]() { return rng() / 4294967296.; };
        Vec cur;
        for (int mask : helpers)
            if (idx[mask] >= 0)
                cur.push_back(idx[mask]);
        if (cur.empty())
            return;
        Program local;
        Vec chosen;
        auto emit = [&](const vector<int> &sel, int it, bool perturb) {
            int L = N + sel.size();
            vector<vector<Pair>> adj(L);
            for (int p = N; p < L; p++)
                for (auto [a, b] : G[sel[p - N]].es) {
                    adj[a].push_back({b, p});
                    adj[b].push_back({a, p});
                    adj[p].push_back({a, b});
                }
            vector<int> order;
            vector<bool> known(L);
            priority_queue<array<int, 4>> pq;
            for (int i = 0; i < w; i++)
                pq.push({0, i, -1, -1});
            vector<Pair> def(L);
            int todo = N;
            while (todo && !pq.empty()) {
                auto [d, a, m, t] = pq.top();
                pq.pop();
                if (known[a])
                    continue;
                known[a] = true;
                order.push_back(a);
                def[a] = {m, t};
                todo -= a < N;
                for (auto [b, c] : adj[a]) {
                    if (!known[b])
                        swap(b, c);
                    if (known[b] && !known[c])
                        pq.push({d - 100 - (perturb ? int(rng() % 110) : 0), c, a, b});
                }
            }
            if (todo)
                return false;

            Program prog = transpose(w, order, def, inputId);
            if (prog.level > maxdepth && it)
                return false;
            if (prog.level <= maxdepth && prog.betterThan(local)) {
                local = std::move(prog);
                chosen = sel;
            }
            return true;
        };
        if (!emit(cur, 0, false))
            return;
        Vec best = cur;
        vector<int> seen(G.size());
        int tick = 0;
        for (int it = 1; it <= T; it++) {
            if (it % 800 == 0)
                cur = best;
            int drop = min(int(cur.size()), 2 + int(rng() % 11));
            shuffle(cur.begin(), cur.end(), rng);
            vector<int> next;
            DSU s(N);
            for (int i = 1; i < w; i++)
                s.join(0, i);
            auto apply = [&](int u) {
                int n = s.n;
                for (auto [a, b] : G[u].es)
                    s.join(a, b);
                if (n != s.n)
                    next.push_back(u);
            };
            for (int i = drop; i < (int)cur.size(); i++)
                apply(cur[i]);
            int part[MaxTerms];
            double rate = R() * .85;
            while (s.n > 1 && next.size() <= best.size() + 2) {
                int largest = 0;
                for (int i = 0; i < N; i++)
                    if (s.a[i] < s.a[largest])
                        largest = i;
                vector<int> cand;
                tick++;
                for (int i = 0; i < N; i++) {
                    part[i] = s.get(i);
                    if (part[i] != largest)
                        for (int g : incident[i])
                            if (seen[g] != tick)
                                seen[g] = tick, cand.push_back(g);
                }
                int target = -1;
                double value = -1;
                for (int g : cand) {
                    int m = 0, known = 0;
                    for (auto [a, b] : G[g].es) {
                        m += part[a] != part[b];
                        known += part[a] == largest && part[b] == largest;
                    }
                    if (!m || !known)
                        continue;
                    double score = m + R() * rate + (known > 1 ? .02 : 0);
                    if (score > value)
                        target = g, value = score;
                }
                if (target < 0)
                    break;
                apply(target);
            }
            if (s.n > 1 || next.size() > best.size() + 2)
                continue;
            if (next.size() > cur.size() && R() > .025)
                continue;
            if (!emit(next, it, true))
                continue;
            cur = next;
            if (cur.size() <= best.size())
                best = cur;
        }
        for (int j = 1; j <= 100; j++)
            emit(best, T + j, true);
        if (!local.taps.empty()) {
            helpers.clear();
            for (int c : chosen)
                helpers.push_back(G[c].mask);
            if (local.betterThan(winner))
                winner = std::move(local);
        }
    }
};
} // namespace SparseXor
// A plan stores w output taps followed by pairs of fanin indices. The
// same checked plan is reused each time another window is evaluated.
Vec_Int_t *Gia_XorWinSparsePlan(Gia_Man_t *p, Gia_XorWindow_t *win, const unsigned *cols, int rounds,
                                int maxLevel, int verbose) {
    using namespace SparseXor;
    int w = Vec_IntSize(win->vRoots), n = Vec_IntSize(win->vLeaves);
    if (w < 2 || w > 24 || n < 1)
        return nullptr;
    // Use the PO order when available. The window interface itself must
    // remain in topological order for the surrounding GIA builder.
    Vec rank(w, INT_MAX), perm(w);
    iota(perm.begin(), perm.end(), 0);
    Gia_Obj_t *co;
    int i;
    Gia_ManForEachCo(p, co, i) {
        int id = Gia_ObjFaninId0p(p, co);
        int j = Vec_IntFind(win->vRoots, id);
        if (j >= 0)
            rank[j] = min(rank[j], i);
    }
    stable_sort(perm.begin(), perm.end(), [&](int a, int b) { return rank[a] < rank[b]; });
    Vec inputs, terms;
    for (i = 0; i < w; i++)
        terms.push_back(1 << i);
    for (i = 0; i < n; i++) {
        if (!__builtin_parity(cols[i]))
            return nullptr;
        int mask = 0;
        for (int j = 0; j < w; j++)
            mask |= ((cols[i] >> perm[j]) & 1u) << j;
        inputs.push_back(mask);
        if (find(terms.begin(), terms.end(), mask) == terms.end())
            terms.push_back(mask);
        if (terms.size() > MaxTerms)
            return nullptr;
    }
    // Repeatable search profiles. The final acceptance test also checks
    // the actual levels of the full AIG, including arrival times at leaves.
    const bool shallow = maxLevel <= 24;
    const int bound = min(32, maxLevel);
    Vec helpers;
    Program best = greedy(w, inputs, terms, shallow ? 1 : 76, helpers);
    if (best.taps.empty())
        return nullptr;
    if (verbose)
        Abc_Print(1, "xorwin sparse: %d leaves, %d roots, %d target/basis masks, %d greedy XORs (depth %d)\n", n,
                  w, int(terms.size()), int(best.gates.size()), best.level);
    if (best.level > maxLevel)
        best = Program();
    if (rounds > 0 && !helpers.empty()) {
        // Small windows saturate quickly. Do not spend a full-network
        // budget on a handful of equations inside mixed logic.
        int budget = min(rounds, int(terms.size() * terms.size()));
        int first = budget * 9 / 22;
        Reconnect opt(w, inputs, terms);
        if (first)
            opt.run(helpers, shallow ? 5 : 7, first, bound, best);
        if (budget - first)
            opt.run(helpers, shallow ? 13 : 15, budget - first, bound, best);
    }
    if (best.taps.empty())
        return nullptr;
    Vec taps(w);
    for (i = 0; i < w; i++)
        taps[perm[i]] = best.taps[i];
    best.taps.swap(taps);
    if (!best.check(cols, n, w)) {
        Abc_Print(-1, "xorwin: invalid GF(2) schedule discarded.\n");
        return nullptr;
    }
    if (verbose)
        Abc_Print(1, "xorwin sparse: GF(2) verified, %d XORs (depth %d)\n", int(best.gates.size()), best.level);
    Vec_Int_t *v = Vec_IntAlloc(w + 2 * best.gates.size());
    for (int x : best.taps)
        Vec_IntPush(v, x);
    for (auto e : best.gates) {
        Vec_IntPush(v, e.a);
        Vec_IntPush(v, e.b);
    }
    return v;
}
int Gia_XorWinSparseEmit(Gia_Man_t *p, const int *leaves, int n, int w, Vec_Int_t *plan, int *result) {
    if (!plan)
        return 0;
    std::vector<int> sig(leaves, leaves + n);
    sig.reserve(n + (Vec_IntSize(plan) - w) / 2);
    for (int i = w; i < Vec_IntSize(plan); i += 2) {
        int x = sig[Vec_IntEntry(plan, i)], y = sig[Vec_IntEntry(plan, i + 1)];
        sig.push_back(Gia_ManHashXor(p, x, y));
    }
    for (int i = 0; i < w; i++) {
        int t = Vec_IntEntry(plan, i);
        result[i] = (t < 0 ? 0 : sig[t]);
    }
    return 1;
}
ABC_NAMESPACE_IMPL_END
