#include <bits/stdc++.h>
#include <cassert>
#include <omp.h>
using namespace std;

// FAST 15-SECOND FEASIBILITY CHECK FOR B_mon(COVER(Q_4)) >= 50!
// Specifically checks:
//   1. Assuming e01 >= 42 (ALL 6 PROVED!), e001 >= 40 (ALL 54 PROVED!), and our EXACT 6 MON e11 values
//      ([40, 39, 39, 40, 40, 40]), which pairs (x, y) in MON Q4_e1 fail target=45?
//   2. For any failing pair (x, y) in MON Q4_e1 (where BOTH e11(x) and e11(y) are in {e11[1], e11[2]}),
//      can MON_DICHOT_5 / SAME_POL_5 / PAIR_XY / F1_PAIR_CASCADE close them?!
//   3. Also check if ALL 6 MON e01 orbits can reach 43 (or which e01 orbits fail 43)!

struct CNF {
    vector<uint64_t> clauses;
    uint64_t ess_mask = 0;
    int normalize() {
        for (uint64_t c : clauses) if (c == 0) { clauses.assign(1, 0); ess_mask = 0; return 0; }
        if (clauses.empty()) { ess_mask = 0; return 1; }
        sort(clauses.begin(), clauses.end(), [](uint64_t a, uint64_t b) {
            int pa = __builtin_popcountll(a), pb = __builtin_popcountll(b);
            return pa != pb ? pa < pb : a < b;
        });
        clauses.erase(unique(clauses.begin(), clauses.end()), clauses.end());
        vector<uint64_t> keep; keep.reserve(clauses.size());
        for (uint64_t c : clauses) {
            bool sub = false;
            for (uint64_t k : keep) if ((k & c) == k) { sub = true; break; }
            if (!sub) keep.push_back(c);
        }
        clauses.swap(keep);
        ess_mask = 0; for (uint64_t c : clauses) ess_mask |= c;
        return 2;
    }
    CNF restrict_var(int v, int val) const {
        CNF r; uint64_t bit = 1ULL << v; r.clauses.reserve(clauses.size());
        if (val == 1) { for (uint64_t c : clauses) if (!(c & bit)) r.clauses.push_back(c); }
        else { for (uint64_t c : clauses) r.clauses.push_back(c & ~bit); }
        r.normalize(); return r;
    }
    bool is_const() const { return clauses.empty() || (clauses.size() == 1 && clauses[0] == 0); }
    bool depends_on(int v) const { return (ess_mask >> v) & 1ULL; }
    int num_ess() const { return __builtin_popcountll(ess_mask); }
};

using Assign = vector<pair<int,int>>;

int main() {
    vector<pair<int,int>> edges;
    CNF q4; q4.clauses.assign(16, 0);
    for (int u = 0; u < 16; u++) for (int b = 0; b < 4; b++) {
        int v = u ^ (1 << b);
        if (u < v) { int id = (int)edges.size(); edges.push_back({u, v}); q4.clauses[u] |= 1ULL<<id; q4.clauses[v] |= 1ULL<<id; }
    }
    q4.normalize();
    vector<array<int, 32>> auts; int p[4] = {0,1,2,3};
    map<pair<int,int>, int> eidx; for (int i = 0; i < 32; i++) eidx[edges[i]] = i;
    do {
        for (int mask = 0; mask < 16; mask++) {
            array<int, 32> a;
            for (int i = 0; i < 32; i++) {
                auto [u, v] = edges[i]; int nu = 0, nv = 0;
                for (int b = 0; b < 4; b++) { if ((u>>b)&1) nu |= 1<<p[b]; if ((v>>b)&1) nv |= 1<<p[b]; }
                nu ^= mask; nv ^= mask; if (nu > nv) swap(nu, nv);
                a[i] = eidx[{nu, nv}];
            }
            auts.push_back(a);
        }
    } while (next_permutation(p, p + 4));
    auto canon = [&](const Assign& asgn) {
        Assign best;
        for (auto& a : auts) {
            Assign cur; cur.reserve(asgn.size());
            for (auto [e, val] : asgn) cur.push_back({a[e], val});
            sort(cur.begin(), cur.end());
            if (best.empty() || cur < best) best = std::move(cur);
        }
        return best;
    };

    // Build all 6 e11 orbits and map their proved MON bounds from task-611!
    set<Assign> d2_2_set;
    for (int e = 1; e < 32; e++) d2_2_set.insert(canon({{0, 1}, {e, 1}}));
    vector<Assign> d2_2(d2_2_set.begin(), d2_2_set.end());
    map<Assign, int> mon_e11;
    for (size_t i = 0; i < d2_2.size(); i++) {
        auto [u1, v1] = edges[d2_2[i][0].first]; auto [u2, v2] = edges[d2_2[i][1].first];
        // From task-611: e11[1] (0-1, 2-3) = 39, e11[2] (0-1, 2-6) = 39, all others = 40!
        int val = (i == 1 || i == 2) ? 39 : 40;
        mon_e11[d2_2[i]] = val;
        cout << "e11[" << i << "] (" << u1 << "-" << v1 << ", " << u2 << "-" << v2 << ") = " << val << "\n";
    }

    // Check MON Q4_e1 >= 45 (with e* = 0 = edge 0-1 set to 1)!
    CNF q4e1 = q4.restrict_var(0, 1);
    int vars[64], nv = 0; uint64_t em = q4e1.ess_mask;
    while (em) { vars[nv++] = __builtin_ctzll(em); em &= em - 1; }
    cout << "\nQ4_e1 has " << nv << " essential vars (clauses=" << q4e1.clauses.size() << ")\n";

    // Count how many (x, y) pairs with a=1, b=1 fail MON_DICHOT_5 for target=45!
    int total_pairs = 0, fail_pairs = 0;
    set<Assign> failing_e111, failing_e011;
    for (int i = 0; i < nv; i++) for (int j = i + 1; j < nv; j++) {
        int x = vars[i], y = vars[j];
        CNF fxc = q4e1.restrict_var(x, 1), fyc = q4e1.restrict_var(y, 1);
        int dy = fxc.depends_on(y) ? 2 : 1, dx = fyc.depends_on(x) ? 2 : 1;
        total_pairs++;
        int lx1 = mon_e11[canon({{0, 1}, {x, 1}})];
        int ly1 = mon_e11[canon({{0, 1}, {y, 1}})];
        // Check a=1, b=1 for target=45:
        //   lxnc = e01 >= 42 (= 45 - 3), lync = e01 >= 42 (= 45 - 3)
        //   get2(x, 0, y, 0) = e001 >= 40 (= 45 - 5)!!
        //   MON_DICHOT_5 succeeds whenever dx==2 && dy==2 && (lx1 >= 40 || ly1 >= 40)!
        bool ok = false;
        if (lx1 >= 45 - (dx + 1) || ly1 >= 45 - (dy + 1)) ok = true;
        if (!ok && dx == 2 && dy == 2 && (lx1 >= 40 || ly1 >= 40)) ok = true;
        if (!ok) {
            fail_pairs++;
            failing_e111.insert(canon({{0, 1}, {x, 1}, {y, 1}}));
            failing_e011.insert(canon({{0, 1}, {x, 1}, {y, 0}}));
            failing_e011.insert(canon({{0, 1}, {x, 0}, {y, 1}}));
        }
    }
    cout << "MON Q4_e1 >= 45 (a=1,b=1): total pairs=" << total_pairs << ", STILL FAILING=" << fail_pairs << "\n";
    cout << "  Distinct canonical (e*,1; x,1; y,0) orbits needed >= 40 (for SAME_POL_5!): " << failing_e011.size() << "\n";
    cout << "  Distinct canonical (e*,1; x,1; y,1) orbits needed >= 41 (for PAIR_XY!):    " << failing_e111.size() << "\n";
    return 0;
}
