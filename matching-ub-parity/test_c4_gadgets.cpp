#include <bits/stdc++.h>
using namespace std;

// Test if COVER(Q_3) (12 vars, UB_match=19) or F3_noext (7 vars, UB_match=10) or Q3_e0 (11 vars, UB_match=17)
// can BEAT the matching upper bound using C_4 / algebraic / monotone circuit constructions!
// Also test exact monotone circuit search on F3_noext (7 vars, 128-bit TT = two uint64_t!) for <= 9 gates!

struct TT128 {
    uint64_t lo, hi;
    bool operator==(const TT128& o) const { return lo == o.lo && hi == o.hi; }
    TT128 operator&(const TT128& o) const { return {lo & o.lo, hi & o.hi}; }
    TT128 operator|(const TT128& o) const { return {lo | o.lo, hi | o.hi}; }
};

// Verify C_4 + 1-wire (5 gates), C_4 + 2-adj-wires (?), C_4 + 2-opp-wires (?), C_4 + 3-wires (?), C_4 + 4-wires (?)!
// Using exact BFS / IDDFS on monotone circuits for small C_4-augmented gadgets!
using u32 = uint32_t;

int exact_mon_small(int nvars, u32 target, int max_g) {
    u32 mask = (nvars == 5) ? 0xFFFFFFFFU : ((1U << (1 << nvars)) - 1U);
    vector<u32> w(nvars, 0);
    for (int v = 0; v < nvars; v++)
        for (int i = 0; i < (1 << nvars); i++)
            if ((i >> v) & 1) w[v] |= 1U << i;
    function<bool(int, int)> dfs = [&](int rem, int start_i) -> bool {
        int nw = (int)w.size();
        if (rem == 1) {
            for (int i = 0; i < nw; i++)
                for (int j = i + 1; j < nw; j++)
                    if ((w[i] & w[j]) == target || (w[i] | w[j]) == target) return true;
            return false;
        }
        // Simple pruning: at least one input of next gate should be >= start_i for canonical ordering
        for (int i = 0; i < nw; i++) {
            for (int j = max(i + 1, start_i); j < nw; j++) {
                u32 o[2] = {w[i] & w[j], w[i] | w[j]};
                for (int k = 0; k < 2; k++) {
                    if (o[k] == 0 || o[k] == mask) continue;
                    bool dup = false;
                    for (u32 x : w) if (x == o[k]) { dup = true; break; }
                    if (dup) continue;
                    if (o[k] == target) return true;
                    w.push_back(o[k]);
                    if (dfs(rem - 1, i)) return true;
                    w.pop_back();
                }
            }
        }
        return false;
    };
    for (int g = 1; g <= max_g; g++) {
        w.resize(nvars);
        if (dfs(g, 0)) return g;
    }
    return -1;
}

int main() {
    // Test C_4 with 0, 1, 2(adj), 2(opp), 3, 4 extra exterior wires!
    // C_4 edges: 0=(v0,v1), 1=(v1,v2), 2=(v2,v3), 3=(v3,v0)
    // Extra wire e_k on vertex k
    auto eval_c4_ext = [&](int mask_verts) {
        vector<int> ev;
        for (int i = 0; i < 4; i++) if ((mask_verts >> i) & 1) ev.push_back(i);
        int nv = 4 + (int)ev.size();
        u32 tt = 0;
        for (int x = 0; x < (1 << nv); x++) {
            int e0 = (x >> 0) & 1, e1 = (x >> 1) & 1, e2 = (x >> 2) & 1, e3 = (x >> 3) & 1;
            int cov[4] = {e0 | e3, e0 | e1, e1 | e2, e2 | e3};
            for (size_t k = 0; k < ev.size(); k++) cov[ev[k]] |= (x >> (4 + k)) & 1;
            if (cov[0] && cov[1] && cov[2] && cov[3]) tt |= 1U << x;
        }
        return pair<int, u32>{nv, tt};
    };

    // 0 extra wires (4 vars): exact MON = 3 (vs match_ub=5)
    { auto [nv, tt] = eval_c4_ext(0b0000); cout << "C4 + 0 ext: exact MON = " << exact_mon_small(nv, tt, 5) << " (match_ub=5)\n"; }
    // 1 extra wire (5 vars): exact MON = 5 (vs match_ub=6)
    { auto [nv, tt] = eval_c4_ext(0b0001); cout << "C4 + 1 ext: exact MON = " << exact_mon_small(nv, tt, 6) << " (match_ub=6)\n"; }

    // 2 extra wires (6 vars, 64-bit TT): check C4 + 2 adj (v0, v1) and C4 + 2 opp (v0, v2)!!
    // Match_ub for C4 + 2 ext is (8 + 2) - 1 - 2 = 7! Can either beat 7 (i.e. <= 6)?!
    auto check_6var = [&](string name, int mverts, int max_g) {
        vector<int> ev; for (int i = 0; i < 4; i++) if ((mverts >> i) & 1) ev.push_back(i);
        int nv = 6;
        uint64_t target = 0;
        for (int x = 0; x < 64; x++) {
            int e0=(x>>0)&1, e1=(x>>1)&1, e2=(x>>2)&1, e3=(x>>3)&1;
            int cov[4] = {e0|e3, e0|e1, e1|e2, e2|e3};
            for (size_t k = 0; k < ev.size(); k++) cov[ev[k]] |= (x >> (4 + k)) & 1;
            if (cov[0] && cov[1] && cov[2] && cov[3]) target |= 1ULL << x;
        }
        vector<uint64_t> w(6, 0);
        for (int v = 0; v < 6; v++) for (int x = 0; x < 64; x++) if ((x >> v) & 1) w[v] |= 1ULL << x;
        vector<tuple<int,int,char>> sol;
        function<bool(int)> dfs = [&](int rem) -> bool {
            int nw = (int)w.size();
            if (rem == 1) {
                for (int i = 0; i < nw; i++) for (int j = i + 1; j < nw; j++) {
                    if ((w[i] & w[j]) == target) { sol.push_back({i, j, '&'}); return true; }
                    if ((w[i] | w[j]) == target) { sol.push_back({i, j, '|'}); return true; }
                }
                return false;
            }
            for (int i = 0; i < nw; i++) for (int j = i + 1; j < nw; j++) {
                uint64_t o[2] = {w[i] & w[j], w[i] | w[j]};
                char op[2] = {'&', '|'};
                for (int k = 0; k < 2; k++) {
                    if (o[k] == 0 || o[k] == ~0ULL) continue;
                    bool dup = false; for (uint64_t x : w) if (x == o[k]) { dup = true; break; }
                    if (dup) continue;
                    w.push_back(o[k]); sol.push_back({i, j, op[k]});
                    if (o[k] == target || dfs(rem - 1)) return true;
                    sol.pop_back(); w.pop_back();
                }
            }
            return false;
        };
        int found = -1;
        for (int g = 5; g <= max_g; g++) {
            w.resize(6); sol.clear();
            if (dfs(g)) { found = g; break; }
        }
        cout << name << ": exact MON <= " << max_g << " ? " << (found == -1 ? "NONE (>=" + to_string(max_g+1) + ")" : to_string(found)) << " (match_ub=7)\n";
        if (found != -1) {
            for (size_t k = 0; k < sol.size(); k++) {
                auto [a, b, op] = sol[k];
                cout << "    g" << (6+k) << " = w" << a << " " << op << " w" << b << "\n";
            }
        }
    };
    check_6var("C4 + 2 ADJ ext (v0,v1)", 0b0011, 6);
    check_6var("C4 + 2 OPP ext (v0,v2)", 0b0101, 6);
    return 0;
}
