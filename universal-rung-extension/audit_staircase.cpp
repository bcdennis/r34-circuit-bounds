#include <bits/stdc++.h>
#include <cassert>
using namespace std;

// HOSTILE AUDIT + FULL PROOF-TREE DUMPER FOR test_staircase.cpp!!
// Test 1: Dump EVERY node of the 14-node proof of P(k+1) >= S(k) + 10!
// Test 2: Falsification test! Try proving D_bal(k+1) >= P(k) + 10 (FALSE! True value is P(k) + 9!)
//         If it returns PROVED on D_bal(k+1), there is a BUG! If it returns FAIL, examine why!
// Test 3: Also try proving S(k+1) >= S(k) + 8 (FALSE!) and P(k+1) >= S(k) + 11 (FALSE!)!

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

string fmt_state(const SymState& s, const vector<string>& names) {
    if (s.dead_const0) return "CONST0";
    string res = "[";
    for (size_t i = 0; i < s.clauses.size(); i++) {
        if (i) res += " & ";
        res += "(";
        bool first = true;
        for (int v = 0; v < (int)names.size(); v++) if ((s.clauses[i] >> v) & 1ULL) {
            if (!first) res += "|"; first = false; res += names[v];
        }
        res += ")";
    }
    res += "] T(t=";
    if (s.t_val >= 0) res += to_string(s.t_val); else res += names[s.t_var];
    res += ",b=";
    if (s.b_val >= 0) res += to_string(s.b_val); else res += names[s.b_var];
    res += ")";
    return res;
}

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

pair<int, SymState> reduce_sym(SymState s, string* trace = nullptr, const vector<string>* names = nullptr) {
    int saved = 0;
    while (true) {
        if (s.is_const0()) break;
        bool changed = false;
        for (uint64_t c : s.clauses) {
            if (__builtin_popcountll(c) == 1) {
                int v = __builtin_ctzll(c);
                if (trace && names) *trace += "UNIT(" + (*names)[v] + "=1,+1) ";
                s = s.restrict_var(v, 1); saved += 1; changed = true; break;
            }
        }
        if (changed) continue;
        uint64_t pre_mask = 0; for (uint64_t c : s.clauses) pre_mask |= c;
        if (s.t_val == -1 && s.t_var >= 0 && !((pre_mask >> s.t_var) & 1ULL)) {
            if (trace && names) *trace += "BND_DUP(" + (*names)[s.t_var] + "=0,+1) ";
            s = s.restrict_var(s.t_var, 0); saved += 1; changed = true; continue;
        }
        if (s.b_val == -1 && s.b_var >= 0 && !((pre_mask >> s.b_var) & 1ULL)) {
            if (trace && names) *trace += "BND_DUP(" + (*names)[s.b_var] + "=0,+1) ";
            s = s.restrict_var(s.b_var, 0); saved += 1; changed = true; continue;
        }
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
                for (int j = 0; j < sn; j++) if (sigs[j] == sig) {
                    if (trace && names) *trace += "DUP(" + (*names)[v] + "=0,+1) ";
                    s = s.restrict_var(v, 0); saved += 1; changed = true; dup = true; break;
                }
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
                uint64_t cm = 0, t = c; while (t) { cm |= 1ULL << loc[__builtin_ctzll(t)]; t &= t - 1; }
                t = cm; while (t) { int u = __builtin_ctzll(t); adj[u] |= cm & ~(1ULL << u); t &= t - 1; }
            }
            uint64_t all = (n == 64) ? ~0ULL : ((1ULL << n) - 1ULL);
            uint64_t rem = all;
            while (rem) {
                int st = __builtin_ctzll(rem); uint64_t vis = 1ULL << st, q = 1ULL << st;
                while (q) { int u = __builtin_ctzll(q); q &= q - 1; uint64_t nxt = adj[u] & ~vis; vis |= nxt; q |= nxt; }
                rem &= ~vis;
                uint64_t gm = 0; for (int i = 0; i < n; i++) if ((vis >> i) & 1) gm |= 1ULL << vars[i];
                if (gm & bnd_mask) continue;
                PureCNF comp; for (uint64_t c : s.clauses) if (c & gm) comp.clauses.push_back(c);
                comp.normalize();
                if (is_read_once(comp)) {
                    if (trace && names) *trace += "RO_COMP(+" + to_string(comp.num_ess()) + ") ";
                    vector<uint64_t> rest; for (uint64_t c : s.clauses) if (!(c & gm)) rest.push_back(c);
                    s.clauses.swap(rest); s.normalize(); saved += comp.num_ess(); changed = true; break;
                }
            }
            if (changed) continue;
        }
        break;
    }
    return {saved, s};
}

struct AuditProver {
    int tail_lb[2][2];
    int pend_t_lb = -100, pend_b_lb = -100;
    int path2_t_lb = -100, path2_b_lb = -100;
    vector<string> names;
    bool verbose = false;
    long long nodes = 0;

    pair<int, string> known_base(const SymState& s) const {
        if (s.clauses.empty()) return {tail_lb[s.t_val][s.b_val], "TAIL(" + to_string(s.t_val) + "," + to_string(s.b_val) + ")"};
        if (s.clauses.size() == 1 && __builtin_popcountll(s.clauses[0]) == 2) {
            uint64_t c = s.clauses[0];
            if (s.t_val == -1 && s.t_var >= 0 && ((c >> s.t_var) & 1ULL) && s.b_val == 0 && pend_t_lb > -90)
                return {pend_t_lb, "PEND_T"};
            if (s.b_val == -1 && s.b_var >= 0 && ((c >> s.b_var) & 1ULL) && s.t_val == 0 && pend_b_lb > -90)
                return {pend_b_lb, "PEND_B"};
        }
        if (s.clauses.size() == 2) {
            uint64_t c0 = s.clauses[0], c1 = s.clauses[1];
            if (__builtin_popcountll(c0) == 2 && __builtin_popcountll(c1) == 3 && __builtin_popcountll(c0 & c1) == 1) {
                if (s.t_val == -1 && s.t_var >= 0 && s.b_val == 0 && ((c1 >> s.t_var) & 1ULL) && !((c0 >> s.t_var) & 1ULL) && path2_t_lb > -90)
                    return {path2_t_lb, "PATH2_T"};
                if (s.b_val == -1 && s.b_var >= 0 && s.t_val == 0 && ((c1 >> s.b_var) & 1ULL) && !((c0 >> s.b_var) & 1ULL) && path2_b_lb > -90)
                    return {path2_b_lb, "PATH2_B"};
            }
        }
        int et = (s.t_val == -1) ? 1 : s.t_val;
        int eb = (s.b_val == -1) ? 1 : s.b_val;
        return {tail_lb[et][eb], "TAIL_RESTR(" + to_string(et) + "," + to_string(eb) + ")"};
    }

    // Return {ok, proof_lines}
    pair<bool, vector<string>> prove_ge(const SymState& raw_s, int target, int depth = 0) {
        string red;
        auto [saved, s] = reduce_sym(raw_s, &red, &names);
        int need = target - saved;
        string ind(depth * 2, ' ');
        string hdr = ind + "PROVE " + fmt_state(raw_s, names) + " >= " + to_string(target);
        if (saved > 0) hdr += "  [red +" + to_string(saved) + ": " + red + "=> " + fmt_state(s, names) + " >= " + to_string(need) + "]";
        if (s.is_const0()) return {need <= 0, {hdr + " => CONST0"}};
        auto [kb, kname] = known_base(s);
        if (kb >= need) return {true, {hdr + " => BASE " + kname + " = " + to_string(kb)}};
        if (s.clauses.empty()) return {false, {}};
        nodes++;

        int vars[64], nv = 0; uint64_t em = s.ess_mask;
        while (em) { vars[nv++] = __builtin_ctzll(em); em &= em - 1; }
        vector<SymState> f0(nv), f1(nv);
        for (int i = 0; i < nv; i++) { f0[i] = s.restrict_var(vars[i], 0); f1[i] = s.restrict_var(vars[i], 1); }

        for (int i = 0; i < nv; i++) {
            if (!f0[i].is_const0()) {
                auto [ok, tr] = prove_ge(f0[i], need - 1, depth + 1);
                if (ok) { vector<string> out = {hdr + " => PIN_1(" + names[vars[i]] + "=0)"}; out.insert(out.end(), tr.begin(), tr.end()); return {true, out}; }
            }
            if (!f1[i].is_const0()) {
                auto [ok, tr] = prove_ge(f1[i], need - 1, depth + 1);
                if (ok) { vector<string> out = {hdr + " => PIN_1(" + names[vars[i]] + "=1)"}; out.insert(out.end(), tr.begin(), tr.end()); return {true, out}; }
            }
        }
        vector<int> f1_only; vector<int> forced_a(nv, -1);
        vector<vector<string>> f1_tr(nv);
        for (int i = 0; i < nv; i++) {
            if (f0[i].is_const0() || f1[i].is_const0()) continue;
            auto [k0, t0] = prove_ge(f0[i], need - 2, depth + 1);
            auto [k1, t1] = prove_ge(f1[i], need - 2, depth + 1);
            if (k0 && k1) {
                vector<string> out = {hdr + " => FANOUT_SPLIT(" + names[vars[i]] + ")"};
                out.insert(out.end(), t0.begin(), t0.end()); out.insert(out.end(), t1.begin(), t1.end());
                return {true, out};
            }
            if (k0 || k1) { f1_only.push_back(i); forced_a[i] = k0 ? 1 : 0; f1_tr[i] = k0 ? t0 : t1; }
        }
        int nf1 = (int)f1_only.size();
        for (int pi = 0; pi < nf1; pi++) {
            int i = f1_only[pi], a1 = forced_a[i], v1 = vars[i];
            const SymState& fa1 = a1 == 0 ? f0[i] : f1[i];
            const SymState& fa1n = a1 == 0 ? f1[i] : f0[i];
            for (int pj = pi + 1; pj < nf1; pj++) {
                int j = f1_only[pj], a2 = forced_a[j], v2 = vars[j];
                const SymState& ga2 = a2 == 0 ? f0[j] : f1[j];
                vector<string> same_tr;
                if (!fa1.depends_on(v2) && !ga2.depends_on(v1) && fa1.same_fn(ga2)) {
                    SymState fnn = fa1n.restrict_var(v2, 1 - a2);
                    auto [s1, st1] = prove_ge(fa1, need - 2, depth + 1);
                    if (s1) same_tr = st1;
                    else if (!fnn.is_const0()) {
                        auto [s2, st2] = prove_ge(fnn, need - 1, depth + 1);
                        if (s2) same_tr = st2; else continue;
                    } else continue;
                }
                string why; vector<string> neq_tr;
                { SymState fan = fa1.restrict_var(v2, 1-a2); if (!fan.is_const0()) { auto [ok, tr] = prove_ge(fan, need - 3, depth + 1); if (ok) { why = "AN(+3)"; neq_tr = tr; } } }
                if (why.empty()) { SymState fna = fa1n.restrict_var(v2, a2); if (!fna.is_const0()) { auto [ok, tr] = prove_ge(fna, need - 3, depth + 1); if (ok) { why = "NA(+3)"; neq_tr = tr; } } }
                if (why.empty()) { SymState fnn = fa1n.restrict_var(v2, 1-a2); if (!fnn.is_const0()) { auto [ok, tr] = prove_ge(fnn, need - 2, depth + 1); if (ok) { why = "NN(+2)"; neq_tr = tr; } } }
                if (why.empty()) {
                    auto [ok1, tr1] = prove_ge(fa1, need - 3, depth + 1);
                    auto [ok2, tr2] = prove_ge(ga2, need - 3, depth + 1);
                    if (ok1 && ok2) {
                        SymState faa = fa1.restrict_var(v2, a2);
                        if (!faa.is_const0()) {
                            auto [ok3, tr3] = prove_ge(faa, need - 4, depth + 1);
                            if (ok3) { why = "AA(+4)"; neq_tr = tr1; neq_tr.insert(neq_tr.end(), tr2.begin(), tr2.end()); neq_tr.insert(neq_tr.end(), tr3.begin(), tr3.end()); }
                        }
                    }
                }
                if (!why.empty()) {
                    vector<string> out = {hdr + " => F1_PAIR_CASCADE(" + names[v1] + ":a=" + to_string(a1) + ", " + names[v2] + ":a=" + to_string(a2) + ", " + why + ")"};
                    out.push_back(ind + "  [F1 witness for " + names[v1] + "=" + to_string(1-a1) + " >= " + to_string(need-2) + "]:");
                    out.insert(out.end(), f1_tr[i].begin(), f1_tr[i].end());
                    out.push_back(ind + "  [F1 witness for " + names[v2] + "=" + to_string(1-a2) + " >= " + to_string(need-2) + "]:");
                    out.insert(out.end(), f1_tr[j].begin(), f1_tr[j].end());
                    if (!same_tr.empty()) { out.push_back(ind + "  [Same-gate kill]:"); out.insert(out.end(), same_tr.begin(), same_tr.end()); }
                    out.push_back(ind + "  [Distinct-gate kill (" + why + ")]:");
                    out.insert(out.end(), neq_tr.begin(), neq_tr.end());
                    return {true, out};
                }
            }
        }
        return {false, {}};
    }
};

SymState build_rung_plus_pend(vector<string>& names) {
    names = {"r", "e0", "e1", "pe", "px", "tb", "bb"};
    SymState s; s.clauses.assign(3, 0);
    s.clauses[0] = (1ULL<<0)|(1ULL<<1)|(1ULL<<3)|(1ULL<<5);
    s.clauses[1] = (1ULL<<0)|(1ULL<<2)|(1ULL<<6);
    s.clauses[2] = (1ULL<<3)|(1ULL<<4);
    s.t_var = 5; s.b_var = 6; s.t_val = -1; s.b_val = -1;
    s.normalize(); return s;
}

int main() {
    vector<string> names;
    SymState rp = build_rung_plus_pend(names);

    cout << "=== TEST A: FULL PROOF TREE OF P(k+1) >= S(k) + 10 (from P(k)>=S(k)+3) ===\n";
    {
        AuditProver ap; ap.names = names;
        ap.tail_lb[0][0] = 0; ap.tail_lb[1][0] = -3; ap.tail_lb[0][1] = -3; ap.tail_lb[1][1] = -5;
        ap.pend_t_lb = 3; ap.pend_b_lb = 3;
        ap.path2_t_lb = 5; ap.path2_b_lb = 5;
        auto [ok, tr] = ap.prove_ge(rp, 10);
        cout << "RESULT: " << (ok ? "PROVED!" : "FAIL") << " (nodes=" << ap.nodes << ")\n";
        for (auto& l : tr) cout << l << "\n";
        // Falsification check: does it prove 11 (MUST FAIL!)?
        auto [ok11, _11] = ap.prove_ge(rp, 11);
        cout << "SANITY (target=11, MUST FAIL): " << (ok11 ? "***BUG***" : "FAIL (GOOD)") << "\n";
    }

    cout << "\n=== TEST B: FALSIFICATION ON D_bal(k+1) >= P(k) + 10 (FALSE! True = P(k)+9!) ===\n";
    // For D_bal(k+1): Tail T = P_k where far-right pendant has SAME color as t_bnd (OPPOSITE to b_bnd = top-left of new rung!).
    // So pend_t = D_unbal(k) = P(k)+3, pend_b = D_bal(k) = P(k)+2!!
    // And what is path2_t = P_k + P_2 on t_bnd? Setting w=1 leaves P_k + pend on t_bnd + 1 = D_unbal(k)+1 -> +1 = P(k)+5!
    // What is path2_b = P_k + P_2 on b_bnd? Setting w=1 leaves P_k + pend on b_bnd + 1 = D_bal(k)+1 -> +1 = P(k)+4!
    {
        AuditProver ap; ap.names = names;
        ap.tail_lb[0][0] = 0; ap.tail_lb[1][0] = -2; ap.tail_lb[0][1] = -3; ap.tail_lb[1][1] = -5;
        ap.pend_t_lb = 3; ap.pend_b_lb = 2;
        ap.path2_t_lb = 5; ap.path2_b_lb = 4;
        auto [ok10, _10] = ap.prove_ge(rp, 10);
        auto [ok9, _9] = ap.prove_ge(rp, 9);
        cout << "D_bal(k+1) >= P(k)+10 (MUST FAIL!): " << (ok10 ? "***BUG***" : "FAIL (GOOD!!)") << "\n";
        cout << "D_bal(k+1) >= P(k)+9  (TRUE):       " << (ok9 ? "PROVED (GOOD!!)" : "FAIL") << "\n";
    }
    return 0;
}
