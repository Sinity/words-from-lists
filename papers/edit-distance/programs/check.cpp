// Copyright 2026 Sinity. SPDX-License-Identifier: Apache-2.0
// Counts words at a given edit distance by brute force and compares with the formulas of the paper.
// g++ -O2 -std=c++17 -o check check.cpp && ./check          about ten seconds
#include <algorithm>
#include <cstdio>
#include <cstdlib>
#include <map>
#include <set>
#include <string>
#include <vector>
using namespace std;
typedef long long ll;
typedef vector<int> Word;

static void need(bool ok, const char *what) { if (!ok) { printf("FAILED: %s\n", what); exit(1); } }
static ll choose(ll n, ll k) { if (k < 0 || k > n) return 0; ll r = 1; for (ll i = 1; i <= k; i++) r = r * (n - k + i) / i; return r; }
static ll power(ll a, ll k) { ll r = 1; while (k-- > 0) r *= a; return r; }

// number of words y of the length of x at each distance, by dynamic programming along the tree of all y
struct Sphere {
    int M, L; const Word &x; vector<vector<int>> row; vector<ll> count;
    Sphere(int M, const Word &x) : M(M), L(x.size()), x(x), row(L + 1, vector<int>(L + 1)), count(L + 1, 0) {
        for (int j = 0; j <= L; j++) row[0][j] = j;
        go(0);
    }
    void go(int depth) {
        if (depth == L) { count[row[L][L]]++; return; }
        const vector<int> &p = row[depth]; vector<int> &q = row[depth + 1];
        for (int c = 0; c < M; c++) {
            q[0] = depth + 1;
            for (int j = 1; j <= L; j++) q[j] = min(min(p[j], q[j - 1]) + 1, p[j - 1] + (x[j - 1] != c));
            go(depth + 1);
        }
    }
};

struct Shape { ll R, f, g, A, runs; };
static Shape shape(const Word &x) {
    int L = x.size(); Shape s = {0, 1, 1, 0, 1};
    for (int i = 0; i + 1 < L; i++) s.R += x[i] != x[i + 1];
    while (s.f < L && x[s.f] == x[0]) s.f++;
    while (s.g < L && x[L - 1 - s.g] == x[L - 1]) s.g++;
    for (int i = 0; i < L; i++) for (int j = i + 1; j < L && x[j] != x[j - 1] && (j < i + 2 || x[j] == x[j - 2]); j++) s.A += j >= i + 2;
    s.runs = s.R + 1; return s;
}
static ll theorem1(ll M, ll L, const Shape &s) { return choose(L, 2) * (M - 1) * (M - 1) + (M - 1) * ((s.R - 2) * L + s.f + s.g) - s.A; }
static ll theorem2(ll M, ll L) { return choose(L, 2) * (M - 1) * (M - 1) + (M - 1) * (L - 1) * (L - 2); }
static ll theorem3(ll L) {
    ll b = 1; while (2 * b * (b + 1) + 1 < L) b++;
    ll q = L / b, r = L % b; return choose(L, 2) + L * L - (b + 2) * L + 2 - (b - r) * choose(q - 1, 2) - r * choose(q, 2);
}
// number of words that arise from x by one deletion and one insertion
static ll one_and_one(int M, const Word &x) {
    set<Word> s;
    for (size_t i = 0; i < x.size(); i++) { Word u = x; u.erase(u.begin() + i); for (size_t j = 0; j <= u.size(); j++) for (int c = 0; c < M; c++) { Word v = u; v.insert(v.begin() + j, c); s.insert(v); } }
    return s.size();
}

// N_0, ..., N_P for one word: the table of distances keeps only the diagonals -P, ..., P, with values capped at P + 1
static vector<ll> band(const Word &x, int M, int P) {
    int L = x.size(); map<vector<char>, ll> cur, next; vector<char> s(2 * P + 1, P + 1);
    for (int d = 0; d <= P && d <= L; d++) s[P + d] = d;
    cur[s] = 1;
    for (int i = 1; i <= L; i++, cur.swap(next)) {
        next.clear();
        for (auto &[old, n] : cur) for (int c = 0; c < M; c++) {
            vector<char> t(2 * P + 1, P + 1); bool alive = false;
            for (int d = -P; d <= P; d++) {
                int j = i + d, v = P + 1; if (j < 0 || j > L) continue;
                if (j == 0) v = min(v, i); else { v = min(v, old[P + d] + (x[j - 1] != c)); if (d > -P) v = min(v, t[P + d - 1] + 1); }
                if (d < P) v = min(v, old[P + d + 1] + 1);
                t[P + d] = v; alive |= v <= P;
            }
            if (alive) next[t] += n;
        }
    }
    vector<ll> r(P + 1, 0); for (auto &[t, n] : cur) if (t[P] <= P) r[t[P]] += n;
    return r;
}
// p! times the leading coefficient in Theorem 4
static ll tau(ll M, ll p) { ll s = 0; for (ll k = 0; 2 * k <= p; k++) s += choose(p, k) * choose(p - k, k) * power(M - 1, p - k); return s; }

int main() {
    // the table of the question, https://mathoverflow.net/questions/28195
    map<pair<int, int>, vector<ll>> table = {
        {{2,1},{1,1}}, {{3,1},{1,2}}, {{4,1},{1,3}}, {{2,2},{1,2,1}}, {{3,2},{1,4,4}}, {{4,2},{1,6,9}}, {{2,3},{1,3,4,1}}, {{3,3},{1,6,16,8}}, {{4,3},{1,9,33,27}},
        {{2,4},{1,4,9,4,1}}, {{3,4},{1,8,36,35,16}}, {{4,4},{1,12,72,130,81}}, {{2,5},{1,5,16,11,5,1}}, {{3,5},{1,10,64,124,80,32}}, {{4,5},{1,15,126,410,438,243}},
        {{2,6},{1,6,27,28,15,6,1}}, {{3,6},{1,12,100,306,302,192,64}}, {{4,6},{1,18,195,942,1938,1458,729}}, {{2,7},{1,7,40,60,39,21,7,1}}, {{3,7},{1,14,144,612,1030,712,448,128}},
        {{4,7},{1,21,279,1807,5803,6966,5103,2187}}, {{2,8},{1,8,56,113,97,56,28,8,1}}, {{3,8},{1,16,196,1074,2716,2575,1792,1024,256}}, {{4,8},{1,24,378,3086,13716,28310,23414,17496,6561}},
        {{2,9},{1,9,74,194,216,135,84,36,9,1}}, {{3,9},{1,18,256,1724,5956,8315,6309,4608,2304,512}}, {{2,10},{1,10,95,311,448,321,210,120,45,10,1}}};
    size_t seen = 0; ll words = 0;
    for (auto [M, top] : vector<pair<int, int>>{{2, 13}, {3, 9}, {4, 8}, {5, 7}}) for (int L = 1; L <= top; L++) {
        vector<ll> best(L + 1, 0); vector<vector<Word>> arg(L + 1);
        Word x(L, 0);
        while (true) { // words up to the names of the letters
            Sphere s(M, x); Shape t = shape(x); words++;
            for (int p = 0; p <= L; p++) { if (s.count[p] > best[p]) { best[p] = s.count[p]; arg[p].clear(); } if (s.count[p] == best[p]) arg[p].push_back(x); }
            if (L >= 2) need(s.count[2] == theorem1(M, L, t), "Theorem 1");
            if (L <= 7) need(theorem1(M, L, t) == one_and_one(M, x) + choose(L, 2) * (M - 1) * (M - 1) + t.R - 1 - (M - 1) * (3 * L - t.f - t.g), "comparison with one deletion and one insertion");
            int i = L - 1;
            while (i > 0) { int m = *max_element(x.begin(), x.begin() + i); if (x[i] <= m && x[i] + 1 < M) { x[i]++; break; } x[i--] = 0; }
            if (i == 0) break;
        }
        auto it = table.find({M, L});
        if (it != table.end()) { need(it->second == best, "table of the question"); seen++; }
        if (L >= 2 && M == 2) need(best[2] == theorem3(L), "Theorem 3");
        if (L >= 2 && M >= 3) {
            need(best[2] == theorem2(M, L), "Theorem 2");
            for (const Word &w : arg[2]) for (int i = 0; i + 2 < L; i++) need(w[i] != w[i + 1] && w[i] != w[i + 2] && w[i + 1] != w[i + 2], "words of Theorem 2");
        }
        for (int p = 2; p <= L; p++) {
            ll t = choose(L, p) * power(M - 1, p);
            need(best[p] >= t, "words with one letter");
            need((best[p] == t) == (L <= 2 || M * (L - p) + 2 <= L), "range M(L - p) + 2 <= L");
            __int128 f = 1, g = tau(M, p); for (int i = 1; i <= p; i++) f *= i, g *= L + 2 * p;
            need(f * best[p] <= g, "upper bound in Theorem 4");
            if (M * M * M * (L - p) <= L) { need(best[p] == t, "Theorem 5"); for (const Word &w : arg[p]) need(shape(w).R <= 1, "words of Theorem 5"); }
            if (L >= 3) { Word w(L, 1); w[0] = w[L - 1] = 0; need((Sphere(M, w).count[p] > t) == (M * (L - p) + 2 > L), "Proposition 6"); }
        }
        printf("M=%d L=%d:", M, L); for (ll n : best) printf(" %lld", n); puts(""); fflush(stdout);
    }
    need(seen == table.size(), "all rows of the table");
    // two letters: all lengths up to 22 with Theorem 1, and the best number of blocks for larger lengths
    for (int L = 2; L <= 22; L++) {
        ll m = 0; for (ll w = 0; w < (1LL << (L - 1)); w++) { Word x(L); for (int i = 0; i < L; i++) x[i] = w >> i & 1; m = max(m, theorem1(2, L, shape(x))); }
        need(m == theorem3(L), "Theorem 3 for longer words");
    }
    for (ll L = 6; L <= 3000; L++) {
        ll m = 0; for (ll b = 1; 2 * b <= L; b++) { ll q = L / b, r = L % b; m = max(m, choose(L, 2) + L * L - (b + 2) * L + 2 - (b - r) * choose(q - 1, 2) - r * choose(q, 2)); }
        need(m == theorem3(L), "best number of blocks");
        // the lower bounds in Theorem 4 and its proof for p = 2
        for (ll M = 3; M <= 5; M++) if (L >= 26) need(2 * theorem2(M, L) >= tau(M, 2) * (L - 26) * (L - 26), "lower bound in Theorem 4");
        for (ll s = 2; 2 * (4 * s + 5) <= L; s++) { ll n = L - 2 * (4 * s + 5); need(2 * theorem3(L) >= 3 * (n * n - 2 * L * (L / (2 * s + 1) + 1)), "lower bound for two letters"); }
    }
    // Theorem 4: the p-th differences of N_p along the words with period c(ab)^p become constant
    for (int M = 3; M <= 5; M++) for (int p = 1; p <= (M == 3 ? 5 : 4); p++) {
        int T = 2 * p + 1; vector<ll> n;
        for (int m = 1; m <= p + 4; m++) { Word x(m * T); for (int i = 0; i < m * T; i++) x[i] = i % T ? 1 - i % T % 2 : 2; n.push_back(band(x, M, p)[p]); if (m * T <= 9 && M == 3) need(n.back() == Sphere(M, x).count[p], "two ways of counting"); }
        for (int i = 0; i < p; i++) { for (size_t j = 0; j + 1 < n.size(); j++) n[j] = n[j + 1] - n[j]; n.pop_back(); }
        printf("M=%d p=%d: %lld = %lld * %d^%d\n", M, p, n.back(), tau(M, p), T, p);
        need(n.size() == 4 && n[3] == tau(M, p) * power(T, p) && n[2] == n[3], "leading coefficient in Theorem 4");
    }
    need(tau(2, 1) == 1 && tau(2, 2) == 3 && tau(2, 3) == 7 && tau(2, 4) == 19 && tau(3, 3) == 32 && tau(3, 4) == 136 && tau(4, 3) == 81 && tau(4, 4) == 459, "numbers after Theorem 4");
    for (int M = 3; M <= 4; M++) for (int e = 0; e < 2; e++) { int L = (M == 3 ? 9 : 8) - e; auto c = [&](int l) { return table[{M, l}][3]; }; need(c(L) - 3 * c(L - 1) + 3 * c(L - 2) - c(L - 3) == tau(M, 3), "third differences in the table"); }
    printf("%lld words, all checks passed\n", words);
}
