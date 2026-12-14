#include <bits/stdc++.h>
#include <cassert>
using namespace std;

// Emits standalone JSONL proof certificates (compatible with verify_cert_v2.py) using
// F1_PAIR_CASCADE + SAME_POL_5 + MON_DICHOT_5 + all v1 rules for:
//   1. B(COVER(Q_3)) >= 18      (free-complement, +1 over Round-1 / standard gate-elimination!)
//   2. B_mon(COVER(Q_3)) >= 18  (monotone, +1 over Round-1!)
//   3. B(COVER(F_3)) >= 16      (Kupitz's Zenodo 25167495 exact bound!)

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
        vector<uint64_t> keep;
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
        CNF r; uint64_t bit = 1ULL << v;
        if (val == 1) { for (uint64_t c : clauses) if (!(c & bit)) r.clauses.push_back(c); }
        else { for (uint64_t c : clauses) r.clauses.push_back(c & ~bit); }
        r.normalize(); return r;
    }
    bool is_const() const { return clauses.empty() || (clauses.size() == 1 && clauses[0] == 0); }
    bool depends_on(int v) const { return (ess_mask >> v) & 1ULL; }
    int num_ess() const { return __builtin_popcountll(ess_mask); }
};

bool is_read_once(const CNF& f) {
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
        CNF f1, f2; for (uint64_t c : f.clauses) { if (c & gm) f1.clauses.push_back(c); else f2.clauses.push_back(c); }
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
    CNF fA, fB; fA.clauses = cA; fA.normalize(); fB.clauses = cB; fB.normalize();
    if (fA.clauses.size() != cA.size() || fB.clauses.size() != cB.size()) return false;
    return is_read_once(fA) && is_read_once(fB);
}

struct CNFKey { vector<uint64_t> clauses; bool operator==(const CNFKey& o) const { return clauses == o.clauses; } };
struct CNFKeyHash {
    size_t operator()(const CNFKey& k) const {
        size_t h = k.clauses.size();
        for (uint64_t c : k.clauses) h ^= std::hash<uint64_t>{}(c) + 0x9e3779b97f4a7c15ULL + (h << 6) + (h >> 2);
        return h;
    }
};

// Returns canonical CNFKey + permutation map {orig_var -> canon_var}
pair<CNFKey, vector<pair<int,int>>> canon_with_perm(const CNF& f) {
    int vars[64], n = 0; uint64_t em = f.ess_mask;
    while (em) { vars[n++] = __builtin_ctzll(em); em &= em - 1; }
    int m = (int)f.clauses.size(); uint64_t vcolor[64], ccolor[64], inc[64];
    for (int i = 0; i < n; i++) vcolor[i] = 1;
    for (int i = 0; i < m; i++) ccolor[i] = __builtin_popcountll(f.clauses[i]);
    for (int r = 0; r < 2; r++) {
        uint64_t nv[64], nc[64];
        for (int idx = 0; idx < n; idx++) {
            int v = vars[idx], cnt = 0;
            for (int i = 0; i < m; i++) if ((f.clauses[i] >> v) & 1ULL) inc[cnt++] = ccolor[i];
            sort(inc, inc + cnt);
            uint64_t h = vcolor[idx] * 0x9e3779b97f4a7c15ULL + cnt;
            for (int j = 0; j < cnt; j++) h = (h ^ (inc[j] + 0x517cc1b727220a95ULL)) * 0x9e3779b97f4a7c15ULL;
            nv[idx] = h;
        }
        memcpy(vcolor, nv, n * sizeof(uint64_t));
        for (int i = 0; i < m; i++) {
            int cnt = 0;
            for (int idx = 0; idx < n; idx++) if ((f.clauses[i] >> vars[idx]) & 1ULL) inc[cnt++] = vcolor[idx];
            sort(inc, inc + cnt);
            uint64_t h = ccolor[i] * 0x9e3779b97f4a7c15ULL + cnt;
            for (int j = 0; j < cnt; j++) h = (h ^ (inc[j] + 0x517cc1b727220a95ULL)) * 0x9e3779b97f4a7c15ULL;
            nc[i] = h;
        }
        memcpy(ccolor, nc, m * sizeof(uint64_t));
    }
    pair<uint64_t, int> order[64];
    for (int idx = 0; idx < n; idx++) order[idx] = {vcolor[idx], vars[idx]};
    sort(order, order + n);
    int perm[64]; vector<pair<int,int>> pvec;
    for (int idx = 0; idx < n; idx++) { perm[order[idx].second] = idx; pvec.push_back({order[idx].second, idx}); }
    vector<uint64_t> out(m);
    for (int i = 0; i < m; i++) {
        uint64_t nc_mask = 0, t = f.clauses[i];
        while (t) { nc_mask |= 1ULL << perm[__builtin_ctzll(t)]; t &= t - 1; }
        out[i] = nc_mask;
    }
    sort(out.begin(), out.end());
    return {CNFKey{std::move(out)}, std::move(pvec)};
}

string clauses_json(const vector<uint64_t>& cl) {
    string s = "[";
    for (size_t i = 0; i < cl.size(); i++) {
        if (i) s += ",";
        s += "[";
        bool first = true; uint64_t t = cl[i];
        while (t) { int v = __builtin_ctzll(t); t &= t - 1; if (!first) s += ","; first = false; s += to_string(v); }
        s += "]";
    }
    s += "]";
    return s;
}

string ref_json(int cid, const vector<pair<int,int>>& perm) {
    string s = "[" + to_string(cid) + ",{";
    for (size_t i = 0; i < perm.size(); i++) {
        if (i) s += ",";
        s += "\"" + to_string(perm[i].first) + "\":" + to_string(perm[i].second);
    }
    s += "}]";
    return s;
}

struct CertProver {
    bool monotone = false;
    // Key -> {proved_lb, proved_id, failed_min_target}
    struct MemoEntry { int lb = -1; int id = -1; int fail = 1000; };
    unordered_map<CNFKey, MemoEntry, CNFKeyHash> memo;
    vector<string> decls;

    int emit(const CNF& canon_f, const CNFKey& key, int lb, const string& rule, const string& args_json) {
        int id = (int)decls.size();
        decls.push_back("{\"id\":" + to_string(id) + ",\"clauses\":" + clauses_json(canon_f.clauses) +
                        ",\"lb\":" + to_string(lb) + ",\"rule\":\"" + rule + "\",\"args\":" + args_json + "}");
        auto& e = memo[key];
        if (lb > e.lb) { e.lb = lb; e.id = id; }
        return id;
    }

    // Prove raw_f >= target; returns {ok, ref_string_for_raw_f}
    pair<bool, string> prove_ref(const CNF& raw_f, int target) {
        auto [key, perm] = canon_with_perm(raw_f);
        auto it = memo.find(key);
        if (it != memo.end()) {
            if (it->second.lb >= target) return {true, ref_json(it->second.id, perm)};
            if (it->second.fail <= target) return {false, ""};
        }
        // Build canonical CNF to prove directly!
        CNF f; f.clauses = key.clauses; f.normalize();
        int cid = prove_canon(f, key, target);
        if (cid >= 0) return {true, ref_json(cid, perm)};
        memo[key].fail = min(memo[key].fail, target);
        return {false, ""};
    }

    int prove_canon(const CNF& f, const CNFKey& key, int target) {
        if (target <= 0) return emit(f, key, 0, "BASE_CONST", "{}");
        if (f.is_const()) return -1;
        int nv = f.num_ess();
        if (nv - 1 >= target) return emit(f, key, nv - 1, "BASE_ESS", "{}");
        if (nv >= 4 && !is_read_once(f) && nv >= target) return emit(f, key, nv, "BASE_NON_RO", "{}");
        if (nv <= 1) return -1;

        // 1. Exact single-step reductions
        if (f.clauses.size() >= 2) {
            for (uint64_t c : f.clauses) if (__builtin_popcountll(c) == 1) {
                int v = __builtin_ctzll(c);
                auto [ok, r] = prove_ref(f.restrict_var(v, 1), target - 1);
                if (ok) return emit(f, key, target, "REDUCE_UNIT", "{\"v\":" + to_string(v) + ",\"child\":" + r + "}");
                return -1;
            }
        }
        int m = (int)f.clauses.size();
        if (m <= 64) {
            uint64_t sigs[64]; int vs[64]; int sn = 0; uint64_t em = f.ess_mask;
            while (em) {
                int v = __builtin_ctzll(em); em &= em - 1;
                uint64_t sig = 0; for (int i = 0; i < m; i++) if ((f.clauses[i] >> v) & 1ULL) sig |= 1ULL << i;
                for (int j = 0; j < sn; j++) if (sigs[j] == sig) {
                    auto [ok, r] = prove_ref(f.restrict_var(v, 0), target - 1);
                    if (ok) return emit(f, key, target, "REDUCE_DUP", "{\"u\":" + to_string(vs[j]) + ",\"v\":" + to_string(v) + ",\"child\":" + r + "}");
                    return -1;
                }
                sigs[sn] = sig; vs[sn] = v; sn++;
            }
        }
        // Read-once component
        {
            int vars[64], n = 0; uint64_t em = f.ess_mask;
            while (em) { vars[n++] = __builtin_ctzll(em); em &= em - 1; }
            int loc[64]; for (int i = 0; i < n; i++) loc[vars[i]] = i;
            uint64_t adj[64] = {0};
            for (uint64_t c : f.clauses) {
                uint64_t cm = 0, t = c; while (t) { cm |= 1ULL << loc[__builtin_ctzll(t)]; t &= t - 1; }
                t = cm; while (t) { int u = __builtin_ctzll(t); adj[u] |= cm & ~(1ULL << u); t &= t - 1; }
            }
            uint64_t all = (n == 64) ? ~0ULL : ((1ULL << n) - 1ULL), rem = all;
            vector<uint64_t> comp_gmasks;
            while (rem) {
                int s = __builtin_ctzll(rem); uint64_t vis = 1ULL << s, q = 1ULL << s;
                while (q) { int u = __builtin_ctzll(q); q &= q - 1; uint64_t nxt = adj[u] & ~vis; vis |= nxt; q |= nxt; }
                rem &= ~vis; uint64_t gm = 0;
                for (int i = 0; i < n; i++) if ((vis >> i) & 1) gm |= 1ULL << vars[i];
                comp_gmasks.push_back(gm);
            }
            if (comp_gmasks.size() >= 2) {
                for (uint64_t gm : comp_gmasks) {
                    CNF comp, rest;
                    for (uint64_t c : f.clauses) { if (c & gm) comp.clauses.push_back(c); else rest.clauses.push_back(c); }
                    comp.normalize(); rest.normalize();
                    if (is_read_once(comp)) {
                        int k = comp.num_ess();
                        auto [ok, r] = prove_ref(rest, target - k);
                        if (ok) {
                            string cv = "["; bool fi = true; uint64_t t = gm;
                            while (t) { if (!fi) cv += ","; fi = false; cv += to_string(__builtin_ctzll(t)); t &= t - 1; }
                            cv += "]";
                            return emit(f, key, target, "REDUCE_RO_COMP", "{\"comp_vars\":" + cv + ",\"child\":" + r + "}");
                        }
                        return -1;
                    }
                }
            }
        }

        int vars[64], n = 0; uint64_t em = f.ess_mask;
        while (em) { vars[n++] = __builtin_ctzll(em); em &= em - 1; }
        vector<CNF> f0(n), f1(n);
        for (int i = 0; i < n; i++) { f0[i] = f.restrict_var(vars[i], 0); f1[i] = f.restrict_var(vars[i], 1); }

        // 2. PIN_1
        for (int i = 0; i < n; i++) {
            if (!f0[i].is_const()) { auto [ok, r] = prove_ref(f0[i], target - 1); if (ok) return emit(f, key, target, "PIN_1", "{\"v\":" + to_string(vars[i]) + ",\"val\":0,\"child\":" + r + "}"); }
            if (!f1[i].is_const()) { auto [ok, r] = prove_ref(f1[i], target - 1); if (ok) return emit(f, key, target, "PIN_1", "{\"v\":" + to_string(vars[i]) + ",\"val\":1,\"child\":" + r + "}"); }
        }
        // 3. SPLIT_2 + collect F1_PAIR_CASCADE candidates
        vector<int> f1_only; vector<int> fa(n, -1); vector<string> f1_kill(n);
        for (int i = 0; i < n; i++) {
            if (f0[i].is_const() || f1[i].is_const()) continue;
            auto [k0, r0] = prove_ref(f0[i], target - 2);
            auto [k1, r1] = prove_ref(f1[i], target - 2);
            if (k0 && k1) return emit(f, key, target, "SPLIT_2", "{\"v\":" + to_string(vars[i]) + ",\"child0\":" + r0 + ",\"child1\":" + r1 + "}");
            if (k0) { f1_only.push_back(i); fa[i] = 1; f1_kill[i] = r0; }
            else if (k1) { f1_only.push_back(i); fa[i] = 0; f1_kill[i] = r1; }
        }
        // 4. F1_PAIR_CASCADE
        for (size_t pi = 0; pi < f1_only.size(); pi++) {
            int i = f1_only[pi], a1 = fa[i], v1 = vars[i];
            const CNF& fa1 = a1==0?f0[i]:f1[i], &fa1n = a1==0?f1[i]:f0[i];
            for (size_t pj = pi + 1; pj < f1_only.size(); pj++) {
                int j = f1_only[pj], a2 = fa[j], v2 = vars[j];
                const CNF& ga2 = a2==0?f0[j]:f1[j];
                string eq_json = "";
                bool eq_poss = (!monotone || a1 == a2) && !fa1.depends_on(v2) && !ga2.depends_on(v1) && fa1.clauses == ga2.clauses;
                if (eq_poss) {
                    auto [ok1, r1] = prove_ref(fa1, target - 2);
                    if (ok1) eq_json = "{\"k\":\"A1\",\"c\":" + r1 + "}";
                    else {
                        CNF fnn = fa1n.restrict_var(v2, 1-a2);
                        if (!fnn.is_const()) { auto [ok2, r2] = prove_ref(fnn, target - 1); if (ok2) eq_json = "{\"k\":\"NN\",\"c\":" + r2 + "}"; }
                    }
                    if (eq_json.empty()) continue;
                }
                string neq_json = "";
                { CNF r = fa1.restrict_var(v2, 1-a2); if (!r.is_const()) { auto [ok, rf] = prove_ref(r, target - 3); if (ok) neq_json = "{\"k\":\"AN\",\"c\":" + rf + "}"; } }
                if (neq_json.empty()) { CNF r = fa1n.restrict_var(v2, a2); if (!r.is_const()) { auto [ok, rf] = prove_ref(r, target - 3); if (ok) neq_json = "{\"k\":\"NA\",\"c\":" + rf + "}"; } }
                if (neq_json.empty()) { CNF r = fa1n.restrict_var(v2, 1-a2); if (!r.is_const()) { auto [ok, rf] = prove_ref(r, target - 2); if (ok) neq_json = "{\"k\":\"NN\",\"c\":" + rf + "}"; } }
                if (neq_json.empty()) {
                    auto [ok1, r1] = prove_ref(fa1, target - 3);
                    auto [ok2, r2] = prove_ref(ga2, target - 3);
                    if (ok1 && ok2) {
                        CNF r = fa1.restrict_var(v2, a2);
                        if (!r.is_const()) {
                            auto [ok3, r3] = prove_ref(r, target - 4);
                            if (ok3) neq_json = "{\"k\":\"AA\",\"c_aa\":" + r3 + ",\"c_a1\":" + r1 + ",\"c_a2\":" + r2 + "}";
                        }
                    }
                }
                if (!neq_json.empty()) {
                    string a = "{\"v1\":" + to_string(v1) + ",\"a1\":" + to_string(a1) + ",\"kill_v1\":" + f1_kill[i] +
                               ",\"v2\":" + to_string(v2) + ",\"a2\":" + to_string(a2) + ",\"kill_v2\":" + f1_kill[j];
                    if (eq_poss) a += ",\"eq_witness\":" + eq_json;
                    a += ",\"neq_witness\":" + neq_json + "}";
                    return emit(f, key, target, "F1_PAIR_CASCADE", a);
                }
            }
        }
        // 5. FIRST_GATE
        string cases_json = "{"; bool first_c = true;
        for (int i = 0; i < n; i++) for (int j = i + 1; j < n; j++) {
            int x = vars[i], y = vars[j];
            for (int a = 0; a <= 1; a++) {
                const CNF& fxc = a==0?f0[i]:f1[i]; int dy = fxc.depends_on(y)?2:1;
                for (int b = 0; b <= 1; b++) {
                    if (monotone && a != b) continue;
                    const CNF& fyc = b==0?f0[j]:f1[j]; int dx = fyc.depends_on(x)?2:1;
                    const CNF& fxnc = a==0?f1[i]:f0[i], &fync = b==0?f1[j]:f0[j];
                    string w = "";
                    if (!fxc.is_const()) { auto [ok, r] = prove_ref(fxc, target - (dx + 1)); if (ok) w = "{\"k\":\"CTRL_X\",\"c\":" + r + "}"; }
                    if (w.empty() && !fyc.is_const()) { auto [ok, r] = prove_ref(fyc, target - (dy + 1)); if (ok) w = "{\"k\":\"CTRL_Y\",\"c\":" + r + "}"; }
                    if (w.empty() && dx == 2 && !fxnc.is_const()) { auto [ok, r] = prove_ref(fxnc, target - 2); if (ok) w = "{\"k\":\"NCTRL_X\",\"c\":" + r + "}"; }
                    if (w.empty() && dy == 2 && !fync.is_const()) { auto [ok, r] = prove_ref(fync, target - 2); if (ok) w = "{\"k\":\"NCTRL_Y\",\"c\":" + r + "}"; }
                    if (w.empty() && dx == 2 && !fxc.is_const() && !fxnc.is_const()) {
                        auto [o1, r1] = prove_ref(fxc, target - 4);
                        if (o1) { auto [o2, r2] = prove_ref(fxnc, target - 3); if (o2) w = "{\"k\":\"SPLIT_POL_X\",\"c1\":" + r1 + ",\"c2\":" + r2 + "}"; }
                    }
                    if (w.empty() && dy == 2 && !fyc.is_const() && !fync.is_const()) {
                        auto [o1, r1] = prove_ref(fyc, target - 4);
                        if (o1) { auto [o2, r2] = prove_ref(fync, target - 3); if (o2) w = "{\"k\":\"SPLIT_POL_Y\",\"c1\":" + r1 + ",\"c2\":" + r2 + "}"; }
                    }
                    if (w.empty() && monotone && a == b && dx == 2 && dy == 2 && !fxnc.is_const() && !fync.is_const()) {
                        auto [o1, r1] = prove_ref(fxnc, target - 3);
                        auto [o2, r2] = o1 ? prove_ref(fync, target - 3) : make_pair(false, string(""));
                        if (o1 && o2) {
                            string cs_side, cr;
                            if (!fxc.is_const()) { auto [oc, rc] = prove_ref(fxc, target - 5); if (oc) { cs_side = "x"; cr = rc; } }
                            if (cs_side.empty() && !fyc.is_const()) { auto [oc, rc] = prove_ref(fyc, target - 5); if (oc) { cs_side = "y"; cr = rc; } }
                            if (!cs_side.empty()) {
                                CNF fnc2 = fxnc.restrict_var(y, 1-b);
                                if (!fnc2.is_const()) {
                                    auto [on, rn] = prove_ref(fnc2, target - 5);
                                    if (on) w = "{\"k\":\"MON_DICHOT_5\",\"x_nc\":" + r1 + ",\"y_nc\":" + r2 + ",\"ctrl_side\":\"" + cs_side + "\",\"ctrl\":" + cr + ",\"nc_nc\":" + rn + "}";
                                }
                            }
                        }
                    }
                    if (w.empty() && dx == 2 && dy == 2 && !fxnc.is_const() && !fync.is_const()) {
                        auto [o1, r1] = prove_ref(fxnc, target - 3);
                        auto [o2, r2] = o1 ? prove_ref(fync, target - 3) : make_pair(false, string(""));
                        if (o1 && o2) {
                            CNF fab = fxc.restrict_var(y, 1-b);
                            if (!fab.is_const()) { auto [om, rm] = prove_ref(fab, target - 5); if (om) w = "{\"k\":\"SAME_POL_5\",\"x_nc\":" + r1 + ",\"y_nc\":" + r2 + ",\"side\":\"ab\",\"mix\":" + rm + "}"; }
                            if (w.empty()) {
                                CNF fba = fxnc.restrict_var(y, b);
                                if (!fba.is_const()) { auto [om, rm] = prove_ref(fba, target - 5); if (om) w = "{\"k\":\"SAME_POL_5\",\"x_nc\":" + r1 + ",\"y_nc\":" + r2 + ",\"side\":\"ba\",\"mix\":" + rm + "}"; }
                            }
                        }
                    }
                    if (w.empty() && dx + dy >= 3) {
                        for (int cv = 0; cv <= 1 && w.empty(); cv++) {
                            const CNF& fc = cv==0?f0[i]:f1[i]; if (fc.is_const()) continue;
                            for (int dv = 0; dv <= 1 && w.empty(); dv++) {
                                CNF fcd = fc.restrict_var(y, dv);
                                if (!fcd.is_const()) {
                                    auto [op, rp] = prove_ref(fcd, target - (dx + dy));
                                    if (op) w = "{\"k\":\"PAIR_XY\",\"cx\":" + to_string(cv) + ",\"cy\":" + to_string(dv) + ",\"c\":" + rp + "}";
                                }
                            }
                        }
                    }
                    if (w.empty()) return -1;
                    if (!first_c) cases_json += ",";
                    first_c = false;
                    cases_json += "\"" + to_string(x) + "," + to_string(a) + "," + to_string(y) + "," + to_string(b) + "\":" + w;
                }
            }
        }
        cases_json += "}";
        return emit(f, key, target, "FIRST_GATE", "{\"cases\":" + cases_json + "}");
    }

    void write_cert(const string& path, const string& name, const CNF& root, int target) {
        auto [key, perm] = canon_with_perm(root);
        CNF canon_root; canon_root.clauses = key.clauses; canon_root.normalize();
        int rid = prove_canon(canon_root, key, target);
        assert(rid >= 0);
        ofstream out(path);
        out << "{\"name\":\"" << name << "\",\"mode\":\"" << (monotone ? "monotone" : "free_complement")
            << "\",\"target\":" << target << ",\"root_id\":" << rid
            << ",\"root_clauses\":" << clauses_json(canon_root.clauses) << "}\n";
        for (auto& d : decls) out << d << "\n";
        out.close();
        cout << "Wrote " << path << " (" << decls.size() << " decls, root_id=" << rid << ")\n";
    }
};

int main() {
    CNF q3; q3.clauses.assign(8, 0); int id = 0;
    for (int u = 0; u < 8; u++) for (int b = 0; b < 3; b++) {
        int v = u ^ (1 << b);
        if (u < v) { q3.clauses[u] |= 1ULL<<id; q3.clauses[v] |= 1ULL<<id; id++; }
    }
    q3.normalize();
    {
        CertProver cp; cp.monotone = false;
        cp.write_cert("q3_fc_18.jsonl", "COVER(Q_3) FC >= 18", q3, 18);
    }
    {
        CertProver cp; cp.monotone = true;
        cp.write_cert("q3_mon_18.jsonl", "COVER(Q_3) MON >= 18", q3, 18);
    }
    // Also emit F_3 >= 16!
    CNF f3; f3.clauses.assign(6, 0); id = 0;
    for (int i = 0; i < 3; i++) { int r = id++; f3.clauses[i] |= 1ULL<<r; f3.clauses[3+i] |= 1ULL<<r; }
    for (int i = 0; i < 2; i++) { int t = id++; f3.clauses[i] |= 1ULL<<t; f3.clauses[i+1] |= 1ULL<<t; }
    for (int i = 0; i < 2; i++) { int b = id++; f3.clauses[3+i] |= 1ULL<<b; f3.clauses[3+i+1] |= 1ULL<<b; }
    for (int i = 0; i < 6; i++) { int e = id++; f3.clauses[i] |= 1ULL<<e; }
    f3.normalize();
    {
        CertProver cp; cp.monotone = false;
        cp.write_cert("f3_fc_16.jsonl", "COVER(F_3) FC >= 16", f3, 16);
    }
    return 0;
}
