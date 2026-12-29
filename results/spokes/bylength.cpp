// Find additive periods of fixed tail lengths. For each new length,
// sample the seen-value mask at equal phases of the earlier columns.
#include <algorithm>
#include <array>
#include <bit>
#include <cstdint>
#include <iostream>
#include <map>
#include <numeric>
#include <stdexcept>
#include <vector>
#include <string>

using namespace std;
using Mask = array<uint64_t, 4>;
using Byte = unsigned char;
void put(Mask &m, int v) {
    m[v / 64] |= 1ULL << (v % 64);
}
int mex(const Mask &m) {
    for (int a = 0; a < 4; ++a)
        if (~m[a]) return 64 * a + countr_one(m[a]);
    throw runtime_error("mask exhausted");
}
void slide(Mask &m) {
    for (int w = 0; w < 3; ++w) m[w] = (m[w] >> 16) | (m[w + 1] << 48);
    m[3] >>= 16;
}
int main(int argc, char **argv) {
    if (argc != 3) return 1;
    int N = stoi(argv[1]), S = stoi(argv[2]);
    if (N < 1 || N > 4096 || S < 16 || S > 20000000 || 1LL * (S + 1) * (N + 1) > 2000000000LL)
        return 1;
    vector<int> K(N + 1);
    for (int n = 1; n <= N; n++) {
        Mask m{};
        for (int d = 1; d <= 2; d++)
            for (int i = 0; i + d <= n; ++i) put(m, K[i] ^ K[n - i - d]);
        K[n] = mex(m);
        if (K[n] > 8) return 1;
    }
    vector<vector<Byte>> G(N + 1);
    int P = 16, A = 0;
    cout << "length period onset minimum maximum missing joint cutoff\n";
    for (int n = 0; n <= N; n++) {
        vector<Byte> g;
        Mask seen{};
        map<Mask, int> sample;
        // Process a tile of adjacent spoke counts at a time so that
        // direct cuts can read each earlier length sequentially.
        constexpr int tile = 512;
        array<Mask, tile> cuts;
        int a = -1, p = 0;
        for (int s = 0; s <= S; ++s) {
            int u = s % 16;
            if (u == 0 && s > 0) slide(seen);
            // Prior detachments are all below this aligned boundary.
            if (s >= A && s % P == 0) {
                auto [it, first] = sample.emplace(seen, s);
                if (!first) {
                    a = it->second;
                    p = s - a;
                    break;
                }
            }
            if (s % tile == 0) {
                cuts.fill(Mask{});
                int count = min(tile, S + 1 - s);
                for (int i = 0; i < n; ++i) {
                    int j = n - i - 1;
                    const Byte *v = G[i].data() + s;
                    int x = K[j], y = K[max(0, j - 1)];
                    for (int t = 0; t < count; ++t) {
                        // j=0 repeats the single cut. XOR by K<16 preserves the word.
                        int w = v[t];
                        cuts[t][w / 64] |= (1ULL << ((w ^ x) % 64)) | (1ULL << ((w ^ y) % 64));
                    }
                }
            }
            if (n > 0) put(seen, u ^ K[n - 1]);
            auto opt = seen;
            for (int w = 0; w < 4; ++w) opt[w] |= cuts[s % tile][w];
            int x = n == 0 ? u : mex(opt);
            if (x > u + n || x + 7 < u || (s == 0 && x != K[n])) return 3;
            put(seen, x);
            g.push_back(Byte(x));
        }
        if (!p) {
            cerr << "limit at n=" << n << ", previous period " << P << ", onset " << A << endl;
            return 2;
        }
        int len = int(g.size());
        int onset = a;
        int d = p;
        for (int r = 1; r <= p; ++r) {
            if (p % r != 0) continue;
            bool ok = true;
            for (int s = a; s < len - r; s++)
                if (g[s] - s % 16 != g[s + r] - (s + r) % 16) {
                    ok = false;
                    break;
                }
            if (ok) {
                d = r;
                break;
            }
        }
        while (onset > 0 &&
               g[onset - 1] - (onset - 1) % 16 == g[onset + d - 1] - (onset + d - 1) % 16)
            --onset;
        // p is a multiple of P and of d, so this lcm cannot exceed p.
        P = lcm(P, d);
        A = max(A, onset);
        int lo = 10000, hi = 0;
        vector<bool> occupied(len + n);
        for (int j = 0; j < len; j++) {
            lo = min(lo, int(g[j]) - j % 16);
            hi = max(hi, int(g[j]) - j % 16);
            int z = j - j % 16 + g[j];
            if (occupied[z]) return 4;
            occupied[z] = true;
        }
        {
            // Inspect a longer translated prefix so every possible omission is below the cutoff.
            int extra = n + 16;
            occupied.resize(len + n + extra);
            for (int j = len; j < len + extra; ++j) {
                int z = j - j % 16 + g[a + (j - a) % p];
                if (occupied[z]) return 4;
                occupied[z] = true;
            }
        }
        // By additive periodicity the tail hits all residues. Its first
        // representatives occur through len-1, with value at most len-1+n.
        int bottom = len + n + 16 - 7;
        auto missing = count(occupied.begin(), occupied.begin() + bottom, false);
        cout << n << " " << d << " " << onset << " " << lo << " " << hi << " " << missing << " "
             << P << " " << A << endl;
        g.resize(S + 1);
        for (int t = len; t <= S; ++t) g[t] = g[t - p];
        G[n].swap(g);
        if (n % 128 == 0) cerr << "Checked through length " << n << "." << endl;
    }
}
