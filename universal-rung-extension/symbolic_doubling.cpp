#include <bits/stdc++.h>
#include <cassert>
using namespace std;

// SYMBOLIC BOUNDARY-REDUCTION ENGINE FOR TARGET A (INFINITE LADDER FAMILY F_k)!
// Recognizes BOTH:
//   - Empty prefix: T_k(t_val, b_val) -> S(k), P(k-1)+2, S(k-1)+2
//   - Single pendant attached to t_bnd (with b_val=0) or b_bnd (with t_val=0): P(k)!!
//   - Double pendant attached to (t_bnd, b_bnd): D_same_end(k) [two pendants at SAME end, opposite bipartite colors => balanced => S(k)+5!]
// Tests EXACT universal implications for ALL k:
//   (1) P(k) >= S(k)+3  ===>  S(k+1) >= S(k)+7 ?
//   (2) P(k) >= S(k)+3  &  D_unbal(k) >= S(k)+6  ===>  P(k+1) >= S(k)+10 ?
//   (3) What if we attach m=2, 3 rungs to P_k (with pendant at FAR end)?
//       (So killing one boundary vertex of P_k creates D_unbal(k-1) + 2!)

struct SymState {
    vector<uint64_t> clauses;
    uint64_t ess_mask = 0;
    int t_var = -1, b_var = -1;
    int t_val = -1, b_val = -1;
    bool dead_const0 = false;

    int normalize() {
        for (uint64_t c : clauses) if (c == 0) {
            clauses.assign(1, 0); ess_mask = 0; dead_const0 = true; return 0;
        }
        dead_const0 = false;
        sort(clauses.begin(), clauses.end(), [](uint64_t a, uint64_t b) {
            int pa = __builtin_popcountll(a), pb = __builtin_popcountll(b);
            return pa != pb ? pa < pb : a < b;
        });
        clauses.erase(unique(clauses.begin(), clauses.end()), clauses.end());
        vector<uint64_t> keep;
        for (uint64_t c : clauses) {
            bool sub = false;
            for (uint64_t k : keep) if ((k & c) == k) { sub = true; break; }
            if (!sub) keep.push_back(c);
        }
        clauses.swap(keep);
        ess_mask = 0; for (uint64_t c : clauses) ess_mask |= c;
        if (t_val == -1 && t_var >= 0) ess_mask |= 1ULL << t_var;
        if (b_val == -1 && b_var >= 0) ess_mask |= 1ULL << b_var;
        return 2;
    }
    SymState restrict_var(int v, int val) const {
        SymState r = *this;
        if (r.dead_const0) return r;
        uint64_t bit = 1ULL << v;
        vector<uint64_t> nc;
        if (val == 1) { for (uint64_t c : r.clauses) if (!(c & bit)) nc.push_back(c); }
        else { for (uint64_t c : r.clauses) nc.push_back(c & ~bit); }
        r.clauses.swap(nc);
        if (v == r.t_var) { r.t_val = val; r.t_var = -1; }
        if (v == r.b_var) { r.b_val = val; r.b_var = -1; }
        r.normalize(); return r;
    }
    bool is_const0() const { return dead_const0; }
    bool depends_on(int v) const { return !dead_const0 && ((ess_mask >> v) & 1ULL); }
    bool same_fn(const SymState& o) const {
        return dead_const0 == o.dead_const0 && t_var == o.t_var && b_var == o.b_var &&
               t_val == o.t_val && b_val == o.b_val && clauses == o.clauses;
    }
};

struct PureCNF {
    vector<uint64_t> clauses;
    uint64_t ess_mask = 0;
    void normalize() {
        sort(clauses.begin(), clauses.end(), [](uint64_t a, uint64_t b) {
            int pa = __builtin_popcountll(a), pb = __builtin_popcountll(b);
            return pa != pb ? pa < pb : a < b;
        });
        clauses.erase(unique(clauses.begin(), clauses.end()), clauses.end());
        vector<uint64_t> keep;
        for (uint64_t c : clauses) {
            bool sub = false;
            for (uint64_t k : keep) if ((k & c) == k) { sub = true; break; }
            if (!sub) keep.push_back(c);
        }
        clauses.swap(keep);
        ess_mask = 0; for (uint64_t c : clauses) ess_mask |= c;
    }
    int num_ess() const { return __builtin_popcountll(ess_mask); }
};

bool is_read_once(const PureCNF& f) {
    int k = f.num_ess();
    if (k <= 1) return true;
    int vars[64], n = 0; uint64_t m = f.ess_mask;
    while (m) { vars[n++] = __builtin_ctzll(m); m &= m - 1; }
    int loc[64]; for (int i = 0; i < n; i++) loc[vars[i]] = i;
    uint64_t adj[64] = {0};
    for (uint64_t c : f.clauses) {
        uint64_t cm = 0, t = c;
        while (t) { cm |= 1ULL << loc[__builtin_ctzll(t)]; t &= t - 1; }
        t = cm;
        while (t) { int u = __builtin_ctzll(t); adj[u] |= cm & ~(1ULL << u); t &= t - 1; }
    }
    uint64_t all = (n == 64) ? ~0ULL : ((1ULL << n) - 1ULL);
    uint64_t vis = 1ULL, q = 1ULL;
    while (q) { int u = __builtin_ctzll(q); q &= q - 1; uint64_t nxt = adj[u] & ~vis; vis |= nxt; q |= nxt; }
    if (vis != all) {
        uint64_t gm = 0; for (int i = 0; i < n; i++) if ((vis >> i) & 1) gm |= 1ULL << vars[i];
        PureCNF f1, f2; for (uint64_t c : f.clauses) { if (c & gm) f1.clauses.push_back(c); else f2.clauses.push_back(c); }
        f1.normalize(); f2.normalize(); return is_read_once(f1) && is_read_once(f2);
    }
    uint64_t cvis = 1ULL, cq = 1ULL;
    while (cq) { int u = __builtin_ctzll(cq); cq &= cq - 1; uint64_t nxt = (~adj[u] & all) & ~cvis; cvis |= nxt; cq |= nxt; }
    if (cvis == all) return false;
    uint64_t maskA = 0, maskB = 0;
    for (int i = 0; i < n; i++) { if ((cvis >> i) & 1) maskA |= 1ULL << vars[i]; else maskB |= 1ULL << vars[i]; }
    vector<uint64_t> cA, cB;
    for (uint64_t c : f.clauses) {
        uint64_t a = c & maskA, b = c & maskB;
        if (!a || !b) return false;
        cA.push_back(a); cB.push_back(b);
    }
    sort(cA.begin(), cA.end()); cA.erase(unique(cA.begin(), cA.end()), cA.end());
    sort(cB.begin(), cB.end()); cB.erase(unique(cB.begin(), cB.end()), cB.end());
    if (cA.size() * cB.size() != f.clauses.size()) return false;
    PureCNF fA, fB; fA.clauses = cA; fA.normalize(); fB.clauses = cB; fB.normalize();
    if (fA.clauses.size() != cA.size() || fB.clauses.size() != cB.size()) return false;
    return is_read_once(fA) && is_read_once(fB);
}

pair<int, SymState> reduce_sym(SymState s) {
    int saved = 0;
    while (true) {
        if (s.is_const0()) break;
        bool changed = false;
        for (uint64_t c : s.clauses) {
            if (__builtin_popcountll(c) == 1) { s = s.restrict_var(__builtin_ctzll(c), 1); saved += 1; changed = true; break; }
        }
        if (changed) continue;
        uint64_t pre_mask = 0; for (uint64_t c : s.clauses) pre_mask |= c;
        if (s.t_val == -1 && s.t_var >= 0 && !((pre_mask >> s.t_var) & 1ULL)) { s = s.restrict_var(s.t_var, 0); saved += 1; changed = true; continue; }
        if (s.b_val == -1 && s.b_var >= 0 && !((pre_mask >> s.b_var) & 1ULL)) { s = s.restrict_var(s.b_var, 0); saved += 1; changed = true; continue; }
        int m = (int)s.clauses.size();
        if (m > 0 && m <= 64) {
            uint64_t bnd_mask = 0;
            if (s.t_val == -1 && s.t_var >= 0) bnd_mask |= 1ULL << s.t_var;
            if (s.b_val == -1 && s.b_var >= 0) bnd_mask |= 1ULL << s.b_var;
            uint64_t pure_vars = pre_mask & ~bnd_mask;
            uint64_t sigs[64]; int sn = 0; uint64_t em = pure_vars;
            while (em) {
                int v = __builtin_ctzll(em); em &= em - 1;
                uint64_t sig = 0;
                for (int i = 0; i < m; i++) if ((s.clauses[i] >> v) & 1ULL) sig |= 1ULL << i;
                bool dup = false;
                for (int j = 0; j < sn; j++) if (sigs[j] == sig) { s = s.restrict_var(v, 0); saved += 1; changed = true; dup = true; break; }
                if (dup) break;
                sigs[sn++] = sig;
            }
            if (changed) continue;
        }
        if (!s.clauses.empty()) {
            uint64_t bnd_mask = 0;
            if (s.t_val == -1 && s.t_var >= 0) bnd_mask |= 1ULL << s.t_var;
            if (s.b_val == -1 && s.b_var >= 0) bnd_mask |= 1ULL << s.b_var;
            int vars[64], n = 0; uint64_t em = pre_mask;
            while (em) { vars[n++] = __builtin_ctzll(em); em &= em - 1; }
            int loc[64]; for (int i = 0; i < n; i++) loc[vars[i]] = i;
            uint64_t adj[64] = {0};
            for (uint64_t c : s.clauses) {
                uint64_t cm = 0, t = c;
                while (t) { cm |= 1ULL << loc[__builtin_ctzll(t)]; t &= t - 1; }
                t = cm;
                while (t) { int u = __builtin_ctzll(t); adj[u] |= cm & ~(1ULL << u); t &= t - 1; }
            }
            uint64_t all = (n == 64) ? ~0ULL : ((1ULL << n) - 1ULL);
            uint64_t rem = all;
            while (rem) {
                int st = __builtin_ctzll(rem); uint64_t vis = 1ULL << st, q = 1ULL << st;
                while (q) { int u = __builtin_ctzll(q); q &= q - 1; uint64_t nxt = adj[u] & ~vis; vis |= nxt; q |= nxt; }
                rem &= ~vis;
                uint64_t gm = 0;
                for (int i = 0; i < n; i++) if ((vis >> i) & 1) gm |= 1ULL << vars[i];
                if (gm & bnd_mask) continue;
                PureCNF comp;
                for (uint64_t c : s.clauses) if (c & gm) comp.clauses.push_back(c);
                comp.normalize();
                if (is_read_once(comp)) {
                    vector<uint64_t> rest;
                    for (uint64_t c : s.clauses) if (!(c & gm)) rest.push_back(c);
                    s.clauses.swap(rest); s.normalize();
                    saved += comp.num_ess(); changed = true; break;
                }
            }
            if (changed) continue;
        }
        break;
    }
    return {saved, s};
}

struct SymKey {
    vector<uint64_t> clauses; int t_val, b_val, t_pos, b_pos;
    bool operator==(const SymKey& o) const { return t_val==o.t_val && b_val==o.b_val && t_pos==o.t_pos && b_pos==o.b_pos && clauses==o.clauses; }
};
struct SymKeyHash {
    size_t operator()(const SymKey& k) const {
        size_t h = (k.t_val+2)*131 + (k.b_val+2)*17 + k.t_pos*1009 + k.b_pos*31337;
        for (uint64_t c : k.clauses) h ^= std::hash<uint64_t>{}(c) + 0x9e3779b97f4a7c15ULL + (h << 6) + (h >> 2);
        return h;
    }
};
SymKey make_sym_key(const SymState& s) {
    uint64_t em = s.ess_mask;
    int perm[64]; memset(perm, -1, sizeof(perm)); int nxt = 0, tp = -1, bp = -1;
    if (s.t_val == -1 && s.t_var >= 0) { perm[s.t_var] = nxt; tp = nxt++; em &= ~(1ULL << s.t_var); }
    if (s.b_val == -1 && s.b_var >= 0) { perm[s.b_var] = nxt; bp = nxt++; em &= ~(1ULL << s.b_var); }
    int rem[64], nr = 0; while (em) { rem[nr++] = __builtin_ctzll(em); em &= em - 1; }
    int m = (int)s.clauses.size(); pair<uint64_t, int> ord[64];
    for (int i = 0; i < nr; i++) {
        int v = rem[i]; uint64_t h = 0; int deg = 0;
        for (int j = 0; j < m; j++) if ((s.clauses[j] >> v) & 1ULL) {
            deg++; int sz = __builtin_popcountll(s.clauses[j]);
            int bt = (s.t_val==-1 && s.t_var>=0 && ((s.clauses[j]>>s.t_var)&1ULL)) ? 1 : 0;
            int bb = (s.b_val==-1 && s.b_var>=0 && ((s.clauses[j]>>s.b_var)&1ULL)) ? 2 : 0;
            h += (uint64_t)(sz*4+bt+bb)*(uint64_t)(sz*4+bt+bb+13);
        }
        ord[i] = {((uint64_t)deg << 48) ^ h, v};
    }
    sort(ord, ord + nr); for (int i = 0; i < nr; i++) perm[ord[i].second] = nxt++;
    vector<uint64_t> out(m);
    for (int i = 0; i < m; i++) {
        uint64_t nc = 0, t = s.clauses[i];
        while (t) { nc |= 1ULL << perm[__builtin_ctzll(t)]; t &= t - 1; }
        out[i] = nc;
    }
    sort(out.begin(), out.end());
    return SymKey{std::move(out), s.t_val, s.b_val, tp, bp};
}

struct SymDoubler {
    // Base-case oracle for opaque tail T:
    //   tail_lb[t_val][b_val] when prefix is empty
    //   pend_t_lb: when prefix is a SINGLE 2-clause (v | t_bnd) AND b_val == 0! (i.e. T + pendant on top-left!)
    //   pend_b_lb: when prefix is a SINGLE 2-clause (v | b_bnd) AND t_val == 0! (i.e. T + pendant on bottom-left!)
    int tail_lb[2][2];
    int pend_t_lb = -100;
    int pend_b_lb = -100;
    unordered_map<SymKey, pair<int, int>, SymKeyHash> memo;
    long long nodes = 0, node_limit = 500000;

    int known_base(const SymState& s) const {
        if (s.clauses.empty()) return tail_lb[s.t_val][s.b_val];
        // Check single pendant on t_bnd (with b_val == 0)
        if (s.clauses.size() == 1 && __builtin_popcountll(s.clauses[0]) == 2) {
            uint64_t c = s.clauses[0];
            if (s.t_val == -1 && s.t_var >= 0 && ((c >> s.t_var) & 1ULL) && s.b_val == 0 && pend_t_lb > -90)
                return pend_t_lb;
            if (s.b_val == -1 && s.b_var >= 0 && ((c >> s.b_var) & 1ULL) && s.t_val == 0 && pend_b_lb > -90)
                return pend_b_lb;
        }
        int et = (s.t_val == -1) ? 1 : s.t_val;
        int eb = (s.b_val == -1) ? 1 : s.b_val;
        return tail_lb[et][eb];
    }

    bool prove_ge(const SymState& raw_s, int target) {
        if (nodes > node_limit) return false;
        auto [saved, s] = reduce_sym(raw_s);
        int need = target - saved;
        if (s.is_const0()) return need <= 0;
        if (known_base(s) >= need) return true;
        if (s.clauses.empty()) return false;

        SymKey key = make_sym_key(s);
        auto it = memo.find(key);
        if (it != memo.end()) {
            if (it->second.first >= need) return true;
            if (it->second.second <= need) return false;
        }
        nodes++;

        int vars[64], nv = 0; uint64_t em = s.ess_mask;
        while (em) { vars[nv++] = __builtin_ctzll(em); em &= em - 1; }
        vector<SymState> f0(nv), f1(nv);
        for (int i = 0; i < nv; i++) { f0[i] = s.restrict_var(vars[i], 0); f1[i] = s.restrict_var(vars[i], 1); }
        auto cs = [&](int idx, int val, int req) { return prove_ge(val == 0 ? f0[idx] : f1[idx], req); };

        for (int i = 0; i < nv; i++) {
            if (!f0[i].is_const0() && cs(i, 0, need - 1)) { auto& e = memo[key]; if (e.second==0) e.second=10000; e.first=max(e.first,need); return true; }
            if (!f1[i].is_const0() && cs(i, 1, need - 1)) { auto& e = memo[key]; if (e.second==0) e.second=10000; e.first=max(e.first,need); return true; }
        }
        vector<int> f1_only; vector<int> forced_a(nv, -1);
        for (int i = 0; i < nv; i++) {
            if (f0[i].is_const0() || f1[i].is_const0()) continue;
            bool k0 = cs(i, 0, need - 2), k1 = cs(i, 1, need - 2);
            if (k0 && k1) { auto& e = memo[key]; if (e.second==0) e.second=10000; e.first=max(e.first,need); return true; }
            if (k0 || k1) { f1_only.push_back(i); forced_a[i] = k0 ? 1 : 0; }
        }
        auto check_f1_pair_neq = [&](int i, int a1, int j, int a2) -> bool {
            int v1 = vars[i], v2 = vars[j];
            const SymState& fa1 = a1 == 0 ? f0[i] : f1[i];
            const SymState& fa1n = a1 == 0 ? f1[i] : f0[i];
            if (cs(i, a1, need - 2) || cs(i, 1 - a1, need - 1) || cs(j, a2, need - 2) || cs(j, 1 - a2, need - 1)) return true;
            SymState fan = fa1.restrict_var(v2, 1 - a2); if (!fan.is_const0() && prove_ge(fan, need - 3)) return true;
            SymState fna = fa1n.restrict_var(v2, a2); if (!fna.is_const0() && prove_ge(fna, need - 3)) return true;
            SymState fnn = fa1n.restrict_var(v2, 1 - a2); if (!fnn.is_const0() && prove_ge(fnn, need - 2)) return true;
            if (cs(i, a1, need - 3) && cs(j, a2, need - 3)) {
                SymState faa = fa1.restrict_var(v2, a2); if (!faa.is_const0() && prove_ge(faa, need - 4)) return true;
            }
            return false;
        };
        int nf1 = (int)f1_only.size();
        for (int pi = 0; pi < nf1; pi++) {
            int i = f1_only[pi], a1 = forced_a[i], v1 = vars[i];
            const SymState& fa1 = a1 == 0 ? f0[i] : f1[i];
            const SymState& fa1n = a1 == 0 ? f1[i] : f0[i];
            for (int pj = pi + 1; pj < nf1; pj++) {
                int j = f1_only[pj], a2 = forced_a[j], v2 = vars[j];
                const SymState& ga2 = a2 == 0 ? f0[j] : f1[j];
                if (!fa1.depends_on(v2) && !ga2.depends_on(v1) && fa1.same_fn(ga2)) {
                    SymState fnn = fa1n.restrict_var(v2, 1 - a2);
                    if (!(cs(i, a1, need - 2) || (!fnn.is_const0() && prove_ge(fnn, need - 1)))) continue;
                }
                if (check_f1_pair_neq(i, a1, j, a2)) {
                    auto& e = memo[key]; if (e.second==0) e.second=10000; e.first=max(e.first,need); return true;
                }
            }
        }
        auto& e = memo[key]; if (e.second==0) e.second=10000; e.second=min(e.second,need);
        return false;
    }
};

SymState build_prefix(int m) {
    SymState s; s.clauses.assign(2 * m, 0); int id = 0;
    for (int i = 0; i < m; i++) { int r = id++; s.clauses[i] |= 1ULL<<r; s.clauses[m+i] |= 1ULL<<r; }
    for (int i = 0; i < m - 1; i++) { int t = id++; s.clauses[i] |= 1ULL<<t; s.clauses[i+1] |= 1ULL<<t; }
    for (int i = 0; i < m - 1; i++) { int b = id++; s.clauses[m+i] |= 1ULL<<b; s.clauses[m+i+1] |= 1ULL<<b; }
    for (int i = 0; i < 2 * m; i++) { int e = id++; s.clauses[i] |= 1ULL<<e; }
    int tb = id++, bb = id++;
    s.clauses[m-1] |= 1ULL<<tb; s.clauses[2*m-1] |= 1ULL<<bb;
    s.t_var = tb; s.b_var = bb; s.t_val = -1; s.b_val = -1;
    s.normalize(); return s;
}

int main() {
    // TEST 1: Tail = F_k (rel S(k)=0), WITH P(k) = S(k) + 3 as base case!
    {
        SymDoubler sol;
        sol.tail_lb[0][0] = 0; sol.tail_lb[1][0] = -3; sol.tail_lb[0][1] = -3; sol.tail_lb[1][1] = -5;
        sol.pend_t_lb = 3; sol.pend_b_lb = 3;
        int ok7 = sol.prove_ge(build_prefix(1), 7);
        cout << "UNIVERSAL THEOREM 1: P(k)>=S(k)+3 ==> S(k+1)>=S(k)+7 ? " << (ok7 ? "PROVED!! (" : "FAIL (") << sol.nodes << " nodes)\n";
    }
    // TEST 2: Tail = P_k (pendant at FAR right end, rel P(k)=0)!
    //   Attach 1 rung to the LEFT end of P_k -> gives P_{k+1}!
    //   Boundary states of P_k (rel P(k) = 0):
    //     (0,0): P_k = 0
    //     (1,0): D_unbal(k-1) + 2 (if top-left matches far pendant color!) = -2 (or -3 if balanced!)
    //     (0,1): D_bal(k-1) + 2   = -3
    //     (1,1): P_{k-1} + 2      = -5
    //   Single pendant on top-left of P_k (same bipartite color as far pendant!): D_unbal(k) = P(k) + 3 (= S(k) + 6)!!
    //   Single pendant on bottom-left of P_k (opposite color as far pendant!):  D_bal(k)   = P(k) + 2 (= S(k) + 5)!!
    {
        SymDoubler sol;
        sol.tail_lb[0][0] = 0; sol.tail_lb[1][0] = -3; sol.tail_lb[0][1] = -3; sol.tail_lb[1][1] = -5;
        sol.pend_t_lb = 3; // D_unbal(k) >= P(k) + 3!
        sol.pend_b_lb = 2; // D_bal(k)   >= P(k) + 2 (unconditional!)
        int ok7 = sol.prove_ge(build_prefix(1), 7);
        cout << "UNIVERSAL THEOREM 2: D_unbal(k)>=P(k)+3 ==> P(k+1)>=P(k)+7 ? " << (ok7 ? "PROVED!! (" : "FAIL (") << sol.nodes << " nodes)\n";
        // Check what m=2 gives if we ONLY assume D_unbal(k) >= P(k)+3!
        sol.nodes = 0;
        int ok14 = sol.prove_ge(build_prefix(2), 14);
        cout << "  (m=2 check: P(k+2)>=P(k)+14? " << ok14 << ")\n";
    }
    // TEST 3: Even STRONGER! What if D_unbal(k) >= S(k) + 6 AND P(k) >= S(k) + 2 (NOT +3!)?
    //   Does D_unbal(k) >= S(k) + 6 ALONE imply P(k+1) >= S(k) + 10 (i.e. P(k+1) = 7(k+1)-2) WITHOUT assuming P(k)=7k-2?!
    {
        SymDoubler sol;
        // Relative to S(k) = 0, assuming ONLY P(k) >= 2 (unconditional!) and D_unbal(k) >= 6:
        // Wait: tail is P_k! So (0,0) >= 2, (1,0) >= -1, (0,1) >= -1, (1,1) >= -3, pend_t = D_unbal(k) >= 6, pend_b = D_bal(k) >= 5!
        sol.tail_lb[0][0] = 2; sol.tail_lb[1][0] = -1; sol.tail_lb[0][1] = -1; sol.tail_lb[1][1] = -3;
        sol.pend_t_lb = 6; sol.pend_b_lb = 5;
        int best = 0;
        for (int t = 1; t <= 11; t++) { sol.nodes = 0; if (sol.prove_ge(build_prefix(1), t)) best = t; else break; }
        cout << "UNIVERSAL THEOREM 3: D_unbal(k)>=S(k)+6 (with only P(k)>=S(k)+2) ==> P(k+1)>=S(k)+" << best << " (need 10)\n";
    }
    return 0;
}
