#include <bits/stdc++.h>
#include <cassert>
#include <omp.h>
using namespace std;

// FULL LAYERED PUSH FOR B(COVER(Q_4)) >= 49 AND B_mon(COVER(Q_4)) >= 50 => C(S_4) >= 51!!
// Step 1: Solve Depth 4 (ones=0 -> 39, ones=1 -> 38, ones=2 -> 37) in FC across 32 cores (1.5M limit).
// Step 2: Roll up Depth 4 -> Depth 3 (e000, e001) -> Depth 2 (e00) -> Depth 1 (e0) -> Depth 0 (B(COVER(Q_4)))!
// Step 3: Check MON e01 (>=43 via e001>=41 + e011>=39), MON e11 (>=40), MON Q4_e1 (>=45), and B_mon(COVER(Q_4)) >= 50!!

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

pair<int, CNF> reduce_all(CNF f) {
    int saved = 0;
    while (true) {
        if (f.is_const()) break;
        bool changed = false;
        if (f.clauses.size() >= 2) {
            for (uint64_t c : f.clauses) if (__builtin_popcountll(c) == 1) {
                f = f.restrict_var(__builtin_ctzll(c), 1); saved += 1; changed = true; break;
            }
            if (changed) continue;
        }
        int m = (int)f.clauses.size();
        if (m <= 64) {
            uint64_t sigs[64]; int sn = 0; uint64_t em = f.ess_mask;
            while (em) {
                int v = __builtin_ctzll(em); em &= em - 1;
                uint64_t sig = 0;
                for (int i = 0; i < m; i++) if ((f.clauses[i] >> v) & 1ULL) sig |= 1ULL << i;
                bool dup = false;
                for (int j = 0; j < sn; j++) if (sigs[j] == sig) { f = f.restrict_var(v, 0); saved += 1; changed = true; dup = true; break; }
                if (dup) break;
                sigs[sn++] = sig;
            }
            if (changed) continue;
        }
        int vars[64], n = 0; uint64_t em = f.ess_mask;
        while (em) { vars[n++] = __builtin_ctzll(em); em &= em - 1; }
        if (n >= 2) {
            int loc[64]; for (int i = 0; i < n; i++) loc[vars[i]] = i;
            uint64_t adj[64] = {0};
            for (uint64_t c : f.clauses) {
                uint64_t cm = 0, t = c; while (t) { cm |= 1ULL << loc[__builtin_ctzll(t)]; t &= t - 1; }
                t = cm; while (t) { int u = __builtin_ctzll(t); adj[u] |= cm & ~(1ULL << u); t &= t - 1; }
            }
            uint64_t all = (n == 64) ? ~0ULL : ((1ULL << n) - 1ULL);
            uint64_t rem = all; vector<uint64_t> comp_gmasks;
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
                    if (is_read_once(comp)) { saved += comp.num_ess(); f = rest; changed = true; break; }
                }
                if (changed) continue;
            }
        }
        break;
    }
    return {saved, f};
}

int base_lb(const CNF& f) { if (f.is_const()) return 0; int n = f.num_ess(); return (n<=1)?0:(is_read_once(f)?n-1:n); }
int quick_lb(const CNF& f) { auto [sv, r] = reduce_all(f); return sv + base_lb(r); }

struct CNFKey { vector<uint64_t> clauses; bool operator==(const CNFKey& o) const { return clauses == o.clauses; } };
struct CNFKeyHash {
    size_t operator()(const CNFKey& k) const {
        size_t h = k.clauses.size();
        for (uint64_t c : k.clauses) h ^= std::hash<uint64_t>{}(c) + 0x9e3779b97f4a7c15ULL + (h << 6) + (h >> 2);
        return h;
    }
};
CNFKey make_canon_key(const CNF& f) {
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
    int perm[64]; for (int idx = 0; idx < n; idx++) perm[order[idx].second] = idx;
    vector<uint64_t> out(m);
    for (int i = 0; i < m; i++) {
        uint64_t nc_mask = 0, t = f.clauses[i];
        while (t) { nc_mask |= 1ULL << perm[__builtin_ctzll(t)]; t &= t - 1; }
        out[i] = nc_mask;
    }
    sort(out.begin(), out.end());
    return CNFKey{std::move(out)};
}

struct Solver {
    unordered_map<CNFKey, pair<int, int>, CNFKeyHash> memo;
    bool monotone = false;
    uint64_t nodes = 0, limit = 1500000;
    bool hit_limit = false;

    bool prove(const CNF& raw_f, int target) {
        if (target <= 0) return true;
        auto [saved, f] = reduce_all(raw_f);
        int need = target - saved;
        if (need <= 0) return true;
        if (f.is_const() || f.num_ess() <= 1) return false;
        if (base_lb(f) >= need) return true;
        CNFKey key = make_canon_key(f);
        auto it = memo.find(key);
        if (it != memo.end()) {
            if (it->second.first >= need) return true;
            if (it->second.second <= need) return false;
        }
        if (nodes >= limit) { hit_limit = true; return false; }
        nodes++;

        int vars[64], nv = 0; uint64_t em = f.ess_mask;
        while (em) { vars[nv++] = __builtin_ctzll(em); em &= em - 1; }
        vector<CNF> f0(nv), f1(nv); int qlb0[64], qlb1[64];
        for (int i = 0; i < nv; i++) {
            f0[i] = f.restrict_var(vars[i], 0); f1[i] = f.restrict_var(vars[i], 1);
            qlb0[i] = quick_lb(f0[i]); qlb1[i] = quick_lb(f1[i]);
            if (qlb0[i] >= need - 1 || qlb1[i] >= need - 1 ||
                (!f0[i].is_const() && !f1[i].is_const() && min(qlb0[i], qlb1[i]) >= need - 2)) {
                auto& e = memo[key]; if (e.second == 0) e.second = 1000; e.first = max(e.first, need); return true;
            }
        }
        int p0_lb[64], p1_lb[64], f0_fl[64], f1_fl[64];
        for (int i = 0; i < nv; i++) { p0_lb[i] = qlb0[i]; p1_lb[i] = qlb1[i]; f0_fl[i] = f1_fl[i] = 1000; }
        auto cs = [&](int idx, int val, int req) -> bool {
            if (req <= 0) return true;
            int& plb = (val == 0) ? p0_lb[idx] : p1_lb[idx];
            int& fl = (val == 0) ? f0_fl[idx] : f1_fl[idx];
            if (plb >= req) return true; if (fl <= req) return false;
            bool ok = prove((val == 0) ? f0[idx] : f1[idx], req);
            if (!hit_limit) { if (ok) plb = max(plb, req); else fl = min(fl, req); }
            return ok;
        };
        int vdeg[64] = {0};
        for (uint64_t c : f.clauses) { uint64_t t = c; while (t) { vdeg[__builtin_ctzll(t)]++; t &= t - 1; } }
        int vorder[64]; for (int i = 0; i < nv; i++) vorder[i] = i;
        sort(vorder, vorder + nv, [&](int i, int j) {
            int mi = min(qlb0[i], qlb1[i]), mj = min(qlb0[j], qlb1[j]);
            if (mi != mj) return mi > mj;
            int Mi = max(qlb0[i], qlb1[i]), Mj = max(qlb0[j], qlb1[j]);
            if (Mi != Mj) return Mi > Mj;
            return vdeg[i] < vdeg[j];
        });
        for (int t = 0; t < min(nv, 3); t++) {
            int i = vorder[t]; if (f0[i].is_const() || f1[i].is_const()) continue;
            int fv = (qlb0[i] <= qlb1[i]) ? 0 : 1;
            if (cs(i, fv, need - 2) && cs(i, 1 - fv, need - 2)) {
                auto& e = memo[key]; if (e.second == 0) e.second = 1000; e.first = max(e.first, need); return true;
            }
            if (hit_limit) return false;
        }
        int best_i = -1, best_val = 0, best_q = -1;
        for (int i = 0; i < nv; i++) {
            if (qlb0[i] > best_q) { best_q = qlb0[i]; best_i = i; best_val = 0; }
            if (qlb1[i] > best_q) { best_q = qlb1[i]; best_i = i; best_val = 1; }
        }
        if (best_i >= 0 && best_q >= need - 3 && cs(best_i, best_val, need - 1)) {
            auto& e = memo[key]; if (e.second == 0) e.second = 1000; e.first = max(e.first, need); return true;
        }
        if (hit_limit) return false;

        struct Case { uint8_t i, j, a, b, dx, dy; int qb; };
        vector<Case> cases; cases.reserve(nv * (nv - 1) * 2);
        for (int i = 0; i < nv; i++) for (int j = i + 1; j < nv; j++) {
            int x = vars[i], y = vars[j];
            for (int a = 0; a <= 1; a++) {
                const CNF& fx_c = (a == 0) ? f0[i] : f1[i]; int dy = fx_c.depends_on(y) ? 2 : 1;
                for (int b = 0; b <= 1; b++) {
                    if (monotone && a != b) continue;
                    const CNF& fy_c = (b == 0) ? f0[j] : f1[j]; int dx = fy_c.depends_on(x) ? 2 : 1;
                    const CNF& fx_nc = (a == 0) ? f1[i] : f0[i]; const CNF& fy_nc = (b == 0) ? f1[j] : f0[j];
                    int qb = 0;
                    if (!fx_c.is_const()) qb = max(qb, ((a==0)?qlb0[i]:qlb1[i]) + dx + 1);
                    if (!fy_c.is_const()) qb = max(qb, ((b==0)?qlb0[j]:qlb1[j]) + dy + 1);
                    if (dx == 2 && !fx_nc.is_const()) qb = max(qb, ((a==0)?qlb1[i]:qlb0[i]) + 2);
                    if (dy == 2 && !fy_nc.is_const()) qb = max(qb, ((b==0)?qlb1[j]:qlb0[j]) + 2);
                    if (dx == 2 && !fx_c.is_const() && !fx_nc.is_const())
                        qb = max(qb, min(((a==0)?qlb0[i]:qlb1[i]) + 4, ((a==0)?qlb1[i]:qlb0[i]) + 3));
                    if (dy == 2 && !fy_c.is_const() && !fy_nc.is_const())
                        qb = max(qb, min(((b==0)?qlb0[j]:qlb1[j]) + 4, ((b==0)?qlb1[j]:qlb0[j]) + 3));
                    cases.push_back({(uint8_t)i,(uint8_t)j,(uint8_t)a,(uint8_t)b,(uint8_t)dx,(uint8_t)dy,qb});
                }
            }
        }
        sort(cases.begin(), cases.end(), [](const Case& u, const Case& v){ return u.qb < v.qb; });

        bool all_ok = true;
        for (const auto& c : cases) {
            if (hit_limit) return false;
            int i = c.i, j = c.j, a = c.a, b = c.b, dx = c.dx, dy = c.dy; int y = vars[j];
            const CNF& fx_c = a==0?f0[i]:f1[i], &fy_c = b==0?f0[j]:f1[j], &fx_nc = a==0?f1[i]:f0[i], &fy_nc = b==0?f1[j]:f0[j];
            bool ok = false;
            if (!fx_c.is_const() && cs(i, a, need - (dx + 1))) ok = true;
            if (!ok && !fy_c.is_const() && cs(j, b, need - (dy + 1))) ok = true;
            if (!ok && dx == 2 && !fx_nc.is_const() && cs(i, 1-a, need - 2)) ok = true;
            if (!ok && dy == 2 && !fy_nc.is_const() && cs(j, 1-b, need - 2)) ok = true;
            if (!ok && dx == 2 && !fx_c.is_const() && !fx_nc.is_const() && cs(i, a, need - 4) && cs(i, 1-a, need - 3)) ok = true;
            if (!ok && dy == 2 && !fy_c.is_const() && !fy_nc.is_const() && cs(j, b, need - 4) && cs(j, 1-b, need - 3)) ok = true;
            if (!ok && nv <= 15 && monotone && a == b && dx == 2 && dy == 2 && !fx_nc.is_const() && !fy_nc.is_const()) {
                if (cs(i, 1-a, need - 3) && cs(j, 1-b, need - 3) &&
                    ((!fx_c.is_const() && cs(i, a, need - 5)) || (!fy_c.is_const() && cs(j, b, need - 5)))) {
                    CNF fnc2 = fx_nc.restrict_var(y, 1-b);
                    if (!fnc2.is_const() && prove(fnc2, need - 5)) ok = true;
                }
            }
            if (!ok && nv <= 15 && dx == 2 && dy == 2 && !fx_nc.is_const() && !fy_nc.is_const()) {
                if (cs(i, 1-a, need - 3) && cs(j, 1-b, need - 3)) {
                    CNF fab = fx_c.restrict_var(y, 1-b), fba = fx_nc.restrict_var(y, b);
                    if ((!fab.is_const() && prove(fab, need - 5)) || (!fba.is_const() && prove(fba, need - 5))) ok = true;
                }
            }
            if (!ok && dx + dy >= 3) {
                for (int cv = 0; cv <= 1 && !ok; cv++) {
                    const CNF& fc = cv==0?f0[i]:f1[i]; if (fc.is_const()) continue;
                    for (int dv = 0; dv <= 1 && !ok; dv++) {
                        CNF fcd = fc.restrict_var(y, dv);
                        if (!fcd.is_const() && prove(fcd, need - (dx + dy))) ok = true;
                    }
                }
            }
            if (!ok) { all_ok = false; break; }
        }
        if (all_ok) { auto& e = memo[key]; if (e.second == 0) e.second = 1000; e.first = max(e.first, need); return true; }
        if (hit_limit) return false;

        if (nv <= 14) {
            vector<int> f1_only; vector<int> forced_a(nv, -1);
            for (int t = 0; t < nv; t++) {
                int idx = vorder[t]; if (f0[idx].is_const() || f1[idx].is_const()) continue;
                int hv = (qlb0[idx] >= qlb1[idx]) ? 0 : 1;
                if (!cs(idx, hv, need - 2)) continue;
                if (hit_limit) return false;
                if (cs(idx, 1 - hv, need - 2)) { auto& e = memo[key]; if (e.second==0) e.second=1000; e.first=max(e.first,need); return true; }
                if (hit_limit) return false;
                f1_only.push_back(idx); forced_a[idx] = 1 - hv;
                int i = idx, a1 = forced_a[i], v1 = vars[i];
                for (size_t prev = 0; prev + 1 < f1_only.size(); prev++) {
                    int j = f1_only[prev], a2 = forced_a[j], v2 = vars[j];
                    const CNF& fa1 = a1==0?f0[i]:f1[i], &fa1n = a1==0?f1[i]:f0[i], &ga2 = a2==0?f0[j]:f1[j];
                    if ((!monotone || a1==a2) && !fa1.depends_on(v2) && !ga2.depends_on(v1) && fa1.clauses == ga2.clauses) {
                        CNF fnn = fa1n.restrict_var(v2, 1-a2);
                        if (!(cs(i, a1, need - 2) || (!fnn.is_const() && prove(fnn, need - 1)))) continue;
                    }
                    bool neq = false;
                    CNF fan = fa1.restrict_var(v2, 1-a2); if (!fan.is_const() && prove(fan, need - 3)) neq = true;
                    if (!neq && !hit_limit) { CNF r = fa1n.restrict_var(v2, a2); if (!r.is_const() && prove(r, need - 3)) neq = true; }
                    if (!neq && !hit_limit) { CNF r = fa1n.restrict_var(v2, 1-a2); if (!r.is_const() && prove(r, need - 2)) neq = true; }
                    if (!neq && !hit_limit && cs(i, a1, need - 3) && cs(j, a2, need - 3)) {
                        CNF r = fa1.restrict_var(v2, a2); if (!r.is_const() && prove(r, need - 4)) neq = true;
                    }
                    if (hit_limit) return false;
                    if (neq) { auto& e = memo[key]; if (e.second==0) e.second=1000; e.first=max(e.first,need); return true; }
                }
            }
        }
        if (!hit_limit) { auto& e = memo[key]; if (e.second == 0) e.second = 1000; e.second = min(e.second, need); }
        return false;
    }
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

    vector<set<Assign>> layers(5);
    layers[0].insert(Assign{});
    for (int d = 0; d < 4; d++) {
        for (const auto& rep : layers[d]) {
            uint64_t used = 0; for (auto [e, v] : rep) used |= 1ULL << e;
            for (int e = 0; e < 32; e++) if (!((used >> e) & 1ULL)) {
                for (int v = 0; v <= 1; v++) { Assign nxt = rep; nxt.push_back({e, v}); layers[d + 1].insert(canon(nxt)); }
            }
        }
    }

    // Solve ALL Depth-4 orbits for FC (with smart targets: 39 for ones=0, 38 for ones=1, 37 for ones=2, 36 for ones=3, 35 for ones=4)
    // If a target fails, step down by 1 until proved!
    vector<Assign> d4_vec(layers[4].begin(), layers[4].end());
    vector<int> d4_fc(d4_vec.size(), 0), d4_mon(d4_vec.size(), 0);
    int targets_by_ones[5] = {39, 38, 37, 35, 33};
    uint64_t limits_by_ones[5] = {1500000, 1500000, 400000, 80000, 50000};

    double t0 = omp_get_wtime();
    int lim_fc = 0;
    #pragma omp parallel for schedule(dynamic, 2) reduction(+:lim_fc)
    for (size_t i = 0; i < d4_vec.size(); i++) {
        CNF f = q4; for (auto [e,v] : d4_vec[i]) f = f.restrict_var(e, v);
        if (f.is_const()) { d4_fc[i] = 0; continue; }
        int ones = 0; for (auto [e,v] : d4_vec[i]) ones += v;
        int tgt = targets_by_ones[ones];
        Solver s; s.monotone = false; s.limit = limits_by_ones[ones];
        for (int t = tgt; t >= quick_lb(f); t--) {
            s.nodes = 0; s.hit_limit = false;
            if (s.prove(f, t)) { d4_fc[i] = t; break; }
            if (s.hit_limit && t == tgt) lim_fc++;
        }
    }
    cout << "FC Depth-4 targeted solve done in " << fixed << setprecision(2) << omp_get_wtime() - t0
         << "s (top-target limits=" << lim_fc << ")\n" << flush;

    map<Assign, int> lb_fc;
    for (size_t i = 0; i < d4_vec.size(); i++) lb_fc[d4_vec[i]] = d4_fc[i];

    auto rollup = [&](int d, map<Assign, int>& lb_map, bool mon) {
        for (const auto& rep : layers[d]) {
            CNF f = q4; for (auto [e, v] : rep) f = f.restrict_var(e, v);
            if (f.is_const()) { lb_map[rep] = 0; continue; }
            // Check exact reduction first! (e.g. unit clause when 3 edges of a vertex are 0!)
            auto [sv, fr] = reduce_all(f);
            int vars[64], nv = 0; uint64_t em = f.ess_mask;
            while (em) { vars[nv++] = __builtin_ctzll(em); em &= em - 1; }
            vector<int> l0(nv), l1(nv); vector<CNF> f0(nv), f1(nv);
            for (int i = 0; i < nv; i++) {
                f0[i] = f.restrict_var(vars[i], 0); f1[i] = f.restrict_var(vars[i], 1);
                Assign r0 = rep; r0.push_back({vars[i], 0});
                Assign r1 = rep; r1.push_back({vars[i], 1});
                auto it0 = lb_map.find(canon(r0)); auto it1 = lb_map.find(canon(r1));
                l0[i] = (it0 != lb_map.end()) ? it0->second : quick_lb(f0[i]);
                l1[i] = (it1 != lb_map.end()) ? it1->second : quick_lb(f1[i]);
            }
            auto get2 = [&](int v1, int val1, int v2, int val2) -> int {
                Assign r2 = rep; r2.push_back({v1, val1}); r2.push_back({v2, val2});
                auto it = lb_map.find(canon(r2));
                if (it != lb_map.end()) return it->second;
                return quick_lb(f.restrict_var(v1, val1).restrict_var(v2, val2));
            };
            int best = max(quick_lb(f), lb_map.count(rep) ? lb_map[rep] : 0);
            // Also check REDUCE_UNIT on `f` directly via child lookup!
            if (f.clauses.size() >= 2) {
                for (uint64_t c : f.clauses) if (__builtin_popcountll(c) == 1) {
                    int uv = __builtin_ctzll(c);
                    for (int i = 0; i < nv; i++) if (vars[i] == uv) best = max(best, l1[i] + 1);
                }
            }
            for (int t = best + 1; t <= 56; t++) {
                bool ok = false;
                for (int i = 0; i < nv; i++) {
                    if (!f0[i].is_const() && l0[i] >= t - 1) { ok = true; break; }
                    if (!f1[i].is_const() && l1[i] >= t - 1) { ok = true; break; }
                    if (!f0[i].is_const() && !f1[i].is_const() && l0[i] >= t - 2 && l1[i] >= t - 2) { ok = true; break; }
                }
                if (!ok && d <= 2) {
                    vector<int> f1_only; vector<int> fa(nv, -1);
                    for (int i = 0; i < nv; i++) {
                        if (f0[i].is_const() || f1[i].is_const()) continue;
                        if (l0[i] >= t - 2) { f1_only.push_back(i); fa[i] = 1; }
                        else if (l1[i] >= t - 2) { f1_only.push_back(i); fa[i] = 0; }
                    }
                    for (size_t pi = 0; pi < f1_only.size() && !ok; pi++) {
                        int i = f1_only[pi], a1 = fa[i], v1 = vars[i];
                        const CNF& fa1 = a1 == 0 ? f0[i] : f1[i];
                        for (size_t pj = pi + 1; pj < f1_only.size() && !ok; pj++) {
                            int j = f1_only[pj], a2 = fa[j], v2 = vars[j];
                            const CNF& ga2 = a2 == 0 ? f0[j] : f1[j];
                            if ((!mon || a1 == a2) && !fa1.depends_on(v2) && !ga2.depends_on(v1) && fa1.clauses == ga2.clauses) {
                                int lnn = get2(v1, 1 - a1, v2, 1 - a2);
                                if (!((a1 == 0 ? l0[i] : l1[i]) >= t - 2 || lnn >= t - 1)) continue;
                            }
                            int lan = get2(v1, a1, v2, 1 - a2), lna = get2(v1, 1 - a1, v2, a2);
                            int lnn = get2(v1, 1 - a1, v2, 1 - a2), laa = get2(v1, a1, v2, a2);
                            int la1 = a1 == 0 ? l0[i] : l1[i], la2 = a2 == 0 ? l0[j] : l1[j];
                            if (lan >= t - 3 || lna >= t - 3 || lnn >= t - 2 || (la1 >= t - 3 && la2 >= t - 3 && laa >= t - 4)) ok = true;
                        }
                    }
                }
                if (!ok) {
                    bool fg = true;
                    for (int i = 0; i < nv && fg; i++) for (int j = i + 1; j < nv && fg; j++) {
                        int x = vars[i], y = vars[j];
                        for (int a = 0; a <= 1 && fg; a++) {
                            const CNF& fxc = a == 0 ? f0[i] : f1[i]; int dy = fxc.depends_on(y) ? 2 : 1;
                            for (int b = 0; b <= 1 && fg; b++) {
                                if (mon && a != b) continue;
                                const CNF& fyc = b == 0 ? f0[j] : f1[j]; int dx = fyc.depends_on(x) ? 2 : 1;
                                const CNF& fxnc = a == 0 ? f1[i] : f0[i]; const CNF& fync = b == 0 ? f1[j] : f0[j];
                                int lxc = a == 0 ? l0[i] : l1[i], lxnc = a == 0 ? l1[i] : l0[i];
                                int lyc = b == 0 ? l0[j] : l1[j], lync = b == 0 ? l1[j] : l0[j];
                                bool cok = false;
                                if (!fxc.is_const() && lxc >= t - (dx + 1)) cok = true;
                                if (!cok && !fyc.is_const() && lyc >= t - (dy + 1)) cok = true;
                                if (!cok && dx == 2 && !fxnc.is_const() && lxnc >= t - 2) cok = true;
                                if (!cok && dy == 2 && !fync.is_const() && lync >= t - 2) cok = true;
                                if (!cok && dx == 2 && !fxc.is_const() && !fxnc.is_const() && lxc >= t - 4 && lxnc >= t - 3) cok = true;
                                if (!cok && dy == 2 && !fyc.is_const() && !fync.is_const() && lyc >= t - 4 && lync >= t - 3) cok = true;
                                if (!cok && d <= 2) {
                                    if (mon && a == b && dx == 2 && dy == 2 && !fxnc.is_const() && !fync.is_const() &&
                                        lxnc >= t - 3 && lync >= t - 3 &&
                                        ((!fxc.is_const() && lxc >= t - 5) || (!fyc.is_const() && lyc >= t - 5))) {
                                        if (get2(x, 1 - a, y, 1 - b) >= t - 5) cok = true;
                                    }
                                    if (!cok && dx == 2 && dy == 2 && !fxnc.is_const() && !fync.is_const() &&
                                        lxnc >= t - 3 && lync >= t - 3) {
                                        if (get2(x, a, y, 1 - b) >= t - 5 || get2(x, 1 - a, y, b) >= t - 5) cok = true;
                                    }
                                    if (!cok && dx + dy >= 3) {
                                        for (int cv = 0; cv <= 1 && !cok; cv++)
                                            for (int dv = 0; dv <= 1 && !cok; dv++)
                                                if (get2(x, cv, y, dv) >= t - (dx + dy)) cok = true;
                                    }
                                }
                                if (!cok) fg = false;
                            }
                        }
                    }
                    ok = fg;
                }
                if (ok) best = t; else break;
            }
            lb_map[rep] = best;
        }
    };

    // Rollup FC from Depth 4 -> 0!
    for (int d = 3; d >= 0; d--) {
        rollup(d, lb_fc, false);
        cout << "[FC] Depth " << d << ":\n";
        for (int k1 = 0; k1 <= d; k1++) {
            int mn = 100, mx = 0, cnt = 0, cnt_mn = 0;
            for (auto& r : layers[d]) {
                int o = 0; for (auto [e, v] : r) o += v;
                if (o == k1) { int v = lb_fc[r]; mn = min(mn, v); mx = max(mx, v); cnt++; }
            }
            for (auto& r : layers[d]) {
                int o = 0; for (auto [e, v] : r) o += v;
                if (o == k1 && lb_fc[r] == mn) cnt_mn++;
            }
            cout << "   ones=" << k1 << " (n=" << cnt << "): min=" << mn << " (count=" << cnt_mn << ") max=" << mx << "\n";
        }
    }
    cout << "===> FC B(COVER(Q_4)) >= " << lb_fc[Assign{}] << " <===\n\n" << flush;

    // Now roll up MON starting from the SAME proved FC Depth-4 table (valid for MON too!!),
    // PLUS upgrading any MON e11 to >= 40 where provable!
    map<Assign, int> lb_mon = lb_fc;
    for (int d = 3; d >= 0; d--) {
        rollup(d, lb_mon, true);
        cout << "[MON from FC-D4] Depth " << d << ":\n";
        for (int k1 = 0; k1 <= d; k1++) {
            int mn = 100, mx = 0, cnt = 0, cnt_mn = 0;
            for (auto& r : layers[d]) {
                int o = 0; for (auto [e, v] : r) o += v;
                if (o == k1) { int v = lb_mon[r]; mn = min(mn, v); mx = max(mx, v); cnt++; }
            }
            for (auto& r : layers[d]) {
                int o = 0; for (auto [e, v] : r) o += v;
                if (o == k1 && lb_mon[r] == mn) cnt_mn++;
            }
            cout << "   ones=" << k1 << " (n=" << cnt << "): min=" << mn << " (count=" << cnt_mn << ") max=" << mx << "\n";
        }
    }
    cout << "===> MON B_mon(COVER(Q_4)) >= " << lb_mon[Assign{}] << " <===\n";
    cout << "===> COMBINED C(S_4) >= " << min(lb_mon[Assign{}] + 1, lb_fc[Assign{}] + 2) << " <===\n" << flush;
    return 0;
}
