#include <bits/stdc++.h>
#include <cassert>
using namespace std;

// EMITS A MACHINE-CHECKABLE JSON CERTIFICATE FOR UNIVERSAL THEOREM U:
// For ANY graph cover function T(t, b, z) with distinguished boundary vertices v_t, v_b
// (each having a unique external bit in z, with t in v_t's clause only and b in v_b's clause only,
//  and T(a_t, a_b, z) non-constant for all a_t, a_b in {0,1} and T(0,0,1)=1):
//   If B(T(0,0)) >= B0, B(T(1,0)) >= B0-3, B(T(0,1)) >= B0-3, B(T(1,1)) >= B0-5,
//      B((v | t) & T(t,0)) >= B0+3, and B((v | b) & T(0,b)) >= B0+2,
//   THEN B((r|e0|t) & (r|e1|b) & T(t,b)) >= B0 + 7!
// Uses ONLY 100% tail-invariant rules: REDUCE (UNIT/BND_DUP/DUP/RO_COMP), BASE, PIN_1,
// FANOUT_2_SPLIT, and F1_PAIR_CASCADE (ZERO FIRST_GATE!).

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
    int k = f.num_ess(); if (k <= 1) return true;
    int vars[64], n = 0; uint64_t m = f.ess_mask;
    while (m) { vars[n++] = __builtin_ctzll(m); m &= m - 1; }
    int loc[64]; for (int i = 0; i < n; i++) loc[vars[i]] = i;
    uint64_t adj[64] = {0};
    for (uint64_t c : f.clauses) {
        uint64_t cm = 0, t = c; while (t) { cm |= 1ULL << loc[__builtin_ctzll(t)]; t &= t - 1; }
        t = cm; while (t) { int u = __builtin_ctzll(t); adj[u] |= cm & ~(1ULL << u); t &= t - 1; }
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
        uint64_t a = c & maskA, b = c & maskB; if (!a || !b) return false;
        cA.push_back(a); cB.push_back(b);
    }
    sort(cA.begin(), cA.end()); cA.erase(unique(cA.begin(), cA.end()), cA.end());
    sort(cB.begin(), cB.end()); cB.erase(unique(cB.begin(), cB.end()), cB.end());
    if (cA.size() * cB.size() != f.clauses.size()) return false;
    PureCNF fA, fB; fA.clauses = cA; fA.normalize(); fB.clauses = cB; fB.normalize();
    if (fA.clauses.size() != cA.size() || fB.clauses.size() != cB.size()) return false;
    return is_read_once(fA) && is_read_once(fB);
}

struct NodeRec {
    int id;
    SymState state;
    int target;
    string rule;
    string extra_json;
};

struct CertEmitter {
    int tail_lb[2][2] = {{0, -3}, {-3, -5}};
    int pend_t_lb = 3, pend_b_lb = 2;
    vector<NodeRec> nodes;

    string state_json(const SymState& s) const {
        string out = "{\"clauses\":[";
        for (size_t i = 0; i < s.clauses.size(); i++) {
            if (i) out += ",";
            out += to_string(s.clauses[i]);
        }
        out += "],\"t_var\":" + to_string(s.t_var) + ",\"b_var\":" + to_string(s.b_var) +
               ",\"t_val\":" + to_string(s.t_val) + ",\"b_val\":" + to_string(s.b_val) + "}";
        return out;
    }

    int add_node(const SymState& s, int target, const string& rule, const string& extra) {
        int id = (int)nodes.size();
        nodes.push_back({id, s, target, rule, extra});
        return id;
    }

    // Returns node_id >= 0 if proved, else -1
    int prove(const SymState& s, int target) {
        if (s.is_const0()) return -1;
        // 1. Check base cases BEFORE reductions? Wait: reductions are exact, so check base first if already base!
        if (s.clauses.empty() && s.t_val >= 0 && s.b_val >= 0) {
            int lb = tail_lb[s.t_val][s.b_val];
            if (lb >= target) return add_node(s, target, "BASE_TAIL", "\"lb\":" + to_string(lb));
            return -1;
        }
        if (s.clauses.size() == 1 && __builtin_popcountll(s.clauses[0]) == 2) {
            uint64_t c = s.clauses[0];
            if (s.t_val == -1 && s.t_var >= 0 && ((c >> s.t_var) & 1ULL) && s.b_val == 0 && pend_t_lb >= target)
                return add_node(s, target, "BASE_PEND_T", "\"lb\":" + to_string(pend_t_lb));
            if (s.b_val == -1 && s.b_var >= 0 && ((c >> s.b_var) & 1ULL) && s.t_val == 0 && pend_b_lb >= target)
                return add_node(s, target, "BASE_PEND_B", "\"lb\":" + to_string(pend_b_lb));
        }
        {
            int et = (s.t_val == -1) ? 1 : s.t_val;
            int eb = (s.b_val == -1) ? 1 : s.b_val;
            if (tail_lb[et][eb] >= target)
                return add_node(s, target, "BASE_TAIL_RESTR", "\"et\":" + to_string(et) + ",\"eb\":" + to_string(eb) + ",\"lb\":" + to_string(tail_lb[et][eb]));
        }

        // 2. One-step exact reductions!
        for (uint64_t c : s.clauses) {
            if (__builtin_popcountll(c) == 1) {
                int v = __builtin_ctzll(c);
                int ch = prove(s.restrict_var(v, 1), target - 1);
                if (ch >= 0) return add_node(s, target, "REDUCE_UNIT", "\"v\":" + to_string(v) + ",\"child\":" + to_string(ch));
                return -1;
            }
        }
        uint64_t pre_mask = 0; for (uint64_t c : s.clauses) pre_mask |= c;
        if (s.t_val == -1 && s.t_var >= 0 && !((pre_mask >> s.t_var) & 1ULL)) {
            int ch = prove(s.restrict_var(s.t_var, 0), target - 1);
            if (ch >= 0) return add_node(s, target, "REDUCE_BND_DUP", "\"v\":" + to_string(s.t_var) + ",\"child\":" + to_string(ch));
            return -1;
        }
        if (s.b_val == -1 && s.b_var >= 0 && !((pre_mask >> s.b_var) & 1ULL)) {
            int ch = prove(s.restrict_var(s.b_var, 0), target - 1);
            if (ch >= 0) return add_node(s, target, "REDUCE_BND_DUP", "\"v\":" + to_string(s.b_var) + ",\"child\":" + to_string(ch));
            return -1;
        }
        int m = (int)s.clauses.size();
        if (m > 0) {
            uint64_t bnd_mask = 0;
            if (s.t_val == -1 && s.t_var >= 0) bnd_mask |= 1ULL << s.t_var;
            if (s.b_val == -1 && s.b_var >= 0) bnd_mask |= 1ULL << s.b_var;
            uint64_t pure_vars = pre_mask & ~bnd_mask;
            uint64_t sigs[64]; int vs[64]; int sn = 0; uint64_t em = pure_vars;
            while (em) {
                int v = __builtin_ctzll(em); em &= em - 1;
                uint64_t sig = 0;
                for (int i = 0; i < m; i++) if ((s.clauses[i] >> v) & 1ULL) sig |= 1ULL << i;
                for (int j = 0; j < sn; j++) if (sigs[j] == sig) {
                    int ch = prove(s.restrict_var(v, 0), target - 1);
                    if (ch >= 0) return add_node(s, target, "REDUCE_DUP", "\"v\":" + to_string(v) + ",\"twin\":" + to_string(vs[j]) + ",\"child\":" + to_string(ch));
                    return -1;
                }
                sigs[sn] = sig; vs[sn] = v; sn++;
            }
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
                uint64_t cm = 0, t = c; while (t) { cm |= 1ULL << loc[__builtin_ctzll(t)]; t &= t - 1; }
                t = cm; while (t) { int u = __builtin_ctzll(t); adj[u] |= cm & ~(1ULL << u); t &= t - 1; }
            }
            uint64_t all = (1ULL << n) - 1ULL, rem = all;
            while (rem) {
                int st = __builtin_ctzll(rem); uint64_t vis = 1ULL << st, q = 1ULL << st;
                while (q) { int u = __builtin_ctzll(q); q &= q - 1; uint64_t nxt = adj[u] & ~vis; vis |= nxt; q |= nxt; }
                rem &= ~vis;
                uint64_t gm = 0; for (int i = 0; i < n; i++) if ((vis >> i) & 1) gm |= 1ULL << vars[i];
                if (gm & bnd_mask) continue;
                PureCNF comp; for (uint64_t c : s.clauses) if (c & gm) comp.clauses.push_back(c);
                comp.normalize();
                if (is_read_once(comp)) {
                    SymState rest = s; rest.clauses.clear();
                    for (uint64_t c : s.clauses) if (!(c & gm)) rest.clauses.push_back(c);
                    rest.normalize();
                    int k = comp.num_ess();
                    int ch = prove(rest, target - k);
                    if (ch >= 0) return add_node(s, target, "REDUCE_RO_COMP", "\"comp_mask\":" + to_string(gm) + ",\"k\":" + to_string(k) + ",\"child\":" + to_string(ch));
                    return -1;
                }
            }
        }

        // 3. Branching rules: PIN_1, FANOUT_2_SPLIT, F1_PAIR_CASCADE
        int vars[64], nv = 0; uint64_t em = s.ess_mask;
        while (em) { vars[nv++] = __builtin_ctzll(em); em &= em - 1; }
        vector<SymState> f0(nv), f1(nv);
        for (int i = 0; i < nv; i++) { f0[i] = s.restrict_var(vars[i], 0); f1[i] = s.restrict_var(vars[i], 1); }

        for (int i = 0; i < nv; i++) {
            if (!f0[i].is_const0()) { int ch = prove(f0[i], target - 1); if (ch >= 0) return add_node(s, target, "PIN_1", "\"v\":" + to_string(vars[i]) + ",\"val\":0,\"child\":" + to_string(ch)); }
            if (!f1[i].is_const0()) { int ch = prove(f1[i], target - 1); if (ch >= 0) return add_node(s, target, "PIN_1", "\"v\":" + to_string(vars[i]) + ",\"val\":1,\"child\":" + to_string(ch)); }
        }
        vector<int> f1_only; vector<int> fa(nv, -1), f1_child(nv, -1);
        for (int i = 0; i < nv; i++) {
            if (f0[i].is_const0() || f1[i].is_const0()) continue;
            int c0 = prove(f0[i], target - 2), c1 = prove(f1[i], target - 2);
            if (c0 >= 0 && c1 >= 0) return add_node(s, target, "FANOUT_2_SPLIT", "\"v\":" + to_string(vars[i]) + ",\"c0\":" + to_string(c0) + ",\"c1\":" + to_string(c1));
            if (c0 >= 0) { f1_only.push_back(i); fa[i] = 1; f1_child[i] = c0; }
            else if (c1 >= 0) { f1_only.push_back(i); fa[i] = 0; f1_child[i] = c1; }
        }
        for (size_t pi = 0; pi < f1_only.size(); pi++) {
            int i = f1_only[pi], a1 = fa[i], v1 = vars[i];
            const SymState& fa1 = a1==0?f0[i]:f1[i], &fa1n = a1==0?f1[i]:f0[i];
            for (size_t pj = pi + 1; pj < f1_only.size(); pj++) {
                int j = f1_only[pj], a2 = fa[j], v2 = vars[j];
                const SymState& ga2 = a2==0?f0[j]:f1[j];
                string same_kind = "IMPOSSIBLE"; int same_ch = -1;
                if (!fa1.depends_on(v2) && !ga2.depends_on(v1) && fa1.same_fn(ga2)) {
                    int s1 = prove(fa1, target - 2);
                    if (s1 >= 0) { same_kind = "CTRL_2"; same_ch = s1; }
                    else {
                        SymState fnn = fa1n.restrict_var(v2, 1-a2);
                        int s2 = fnn.is_const0() ? -1 : prove(fnn, target - 1);
                        if (s2 >= 0) { same_kind = "NCTRL_1"; same_ch = s2; }
                        else continue;
                    }
                }
                string neq_kind; int n1 = -1, n2 = -1, n3 = -1;
                { SymState r = fa1.restrict_var(v2, 1-a2); if (!r.is_const0()) { int c = prove(r, target - 3); if (c >= 0) { neq_kind = "AN_3"; n1 = c; } } }
                if (neq_kind.empty()) { SymState r = fa1n.restrict_var(v2, a2); if (!r.is_const0()) { int c = prove(r, target - 3); if (c >= 0) { neq_kind = "NA_3"; n1 = c; } } }
                if (neq_kind.empty()) { SymState r = fa1n.restrict_var(v2, 1-a2); if (!r.is_const0()) { int c = prove(r, target - 2); if (c >= 0) { neq_kind = "NN_2"; n1 = c; } } }
                if (neq_kind.empty()) {
                    int c1 = prove(fa1, target - 3), c2 = prove(ga2, target - 3);
                    if (c1 >= 0 && c2 >= 0) {
                        SymState r = fa1.restrict_var(v2, a2);
                        if (!r.is_const0()) { int c3 = prove(r, target - 4); if (c3 >= 0) { neq_kind = "AA_4"; n1 = c1; n2 = c2; n3 = c3; } }
                    }
                }
                if (!neq_kind.empty()) {
                    string ex = "\"v1\":" + to_string(v1) + ",\"a1\":" + to_string(a1) + ",\"w1\":" + to_string(f1_child[i]) +
                                ",\"v2\":" + to_string(v2) + ",\"a2\":" + to_string(a2) + ",\"w2\":" + to_string(f1_child[j]) +
                                ",\"same_kind\":\"" + same_kind + "\",\"same_ch\":" + to_string(same_ch) +
                                ",\"neq_kind\":\"" + neq_kind + "\",\"n1\":" + to_string(n1) + ",\"n2\":" + to_string(n2) + ",\"n3\":" + to_string(n3);
                    return add_node(s, target, "F1_PAIR_CASCADE", ex);
                }
            }
        }
        return -1;
    }
};

int main() {
    SymState root;
    // Prefix = 1 rung: (r | e0 | tb) & (r | e1 | bb)
    // vars: 0=r, 1=e0, 2=e1, 3=tb, 4=bb
    root.clauses = {(1ULL<<0)|(1ULL<<1)|(1ULL<<3), (1ULL<<0)|(1ULL<<2)|(1ULL<<4)};
    root.t_var = 3; root.b_var = 4; root.t_val = -1; root.b_val = -1;
    root.normalize();

    CertEmitter ce;
    int rid = ce.prove(root, 7);
    assert(rid >= 0);

    // Prune to ONLY reachable nodes from rid (for a minimal clean certificate)!
    vector<bool> keep(ce.nodes.size(), false);
    vector<int> st = {rid};
    auto parse_refs = [&](const NodeRec& nr) {
        vector<int> refs;
        const string& s = nr.extra_json;
        for (string key : {"\"child\":", "\"c0\":", "\"c1\":", "\"w1\":", "\"w2\":", "\"same_ch\":", "\"n1\":", "\"n2\":", "\"n3\":"}) {
            size_t p = s.find(key);
            if (p != string::npos) {
                int v = stoi(s.substr(p + key.size()));
                if (v >= 0) refs.push_back(v);
            }
        }
        return refs;
    };
    while (!st.empty()) {
        int u = st.back(); st.pop_back();
        if (keep[u]) continue;
        keep[u] = true;
        for (int c : parse_refs(ce.nodes[u])) st.push_back(c);
    }
    vector<int> new_id(ce.nodes.size(), -1);
    int nxt = 0;
    for (size_t i = 0; i < ce.nodes.size(); i++) if (keep[i]) new_id[i] = nxt++;

    ofstream out("universal_theorem_u.jsonl");
    for (size_t i = 0; i < ce.nodes.size(); i++) if (keep[i]) {
        const auto& nr = ce.nodes[i];
        // Rewrite child IDs in extra_json
        string ex = nr.extra_json;
        for (string key : {"\"child\":", "\"c0\":", "\"c1\":", "\"w1\":", "\"w2\":", "\"same_ch\":", "\"n1\":", "\"n2\":", "\"n3\":"}) {
            size_t p = ex.find(key);
            if (p != string::npos) {
                size_t val_pos = p + key.size();
                size_t end_pos = ex.find_first_of(",}", val_pos);
                int oldv = stoi(ex.substr(val_pos, end_pos - val_pos));
                if (oldv >= 0) ex.replace(val_pos, end_pos - val_pos, to_string(new_id[oldv]));
            }
        }
        out << "{\"id\":" << new_id[i] << ",\"state\":" << ce.state_json(nr.state)
            << ",\"target\":" << nr.target << ",\"rule\":\"" << nr.rule << "\"," << ex << "}\n";
    }
    out.close();
    cout << "Emitted minimal Universal Theorem U certificate: " << nxt << " nodes (root id=" << new_id[rid] << ")\n";
    return 0;
}
