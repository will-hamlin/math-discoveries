// C++20. Sweep spoke counts and certify the periods at fixed lengths.
// The proposed shifts are validated by the last n entries at length n.
#include <numeric>
#include <algorithm>
#include <array>
#include <bit>
#include <cstdint>
#include <cstdlib>
#include <iostream>
#include <stdexcept>
#include <string>
#include <vector>

using Word = std::uint64_t;
using Byte = std::uint8_t;
constexpr int bits = 256;

struct Mask {
    Word x[bits / 64]{};
    void put(int i) { x[i / 64] |= Word{1} << (i % 64); }
    void unite(const Mask &m) {
        for (int w = 0; w < bits / 64; ++w) x[w] |= m.x[w];
    }
    void slide() {
        for (int w = 0; w + 1 < bits / 64; ++w) x[w] = (x[w] >> 16) | (x[w + 1] << 48);
        x[bits / 64 - 1] >>= 16;
    }
    Byte mex() const {
        for (int w = 0; w < bits / 64; ++w)
            if (~x[w]) return static_cast<Byte>(64 * w + std::countr_one(x[w]));
        throw std::runtime_error("Increase mask capacity");
    }
};

// Direct play on an ordinary path. Checking 168 entries suffices
// for period 12 from 71 by the split argument in the proof.
std::vector<Byte> paths(int N) {
    std::vector<Byte> k(N + 1);
    for (int n = 1; n <= 168; ++n) {
        Mask m;
        for (int d = 1; d <= 2; ++d)
            for (int i = 0; i + d <= n; ++i) m.put(k[i] ^ k[n - d - i]);
        k[n] = m.mex();
        if (k[n] > 8 || (n >= 83 && k[n] != k[n - 12]))
            throw std::runtime_error("Path check failed");
    }
    for (int n = 169; n <= N; ++n) k[n] = k[n - 12];
    return k;
}

int main(int argc, char **argv) try {
    if (argc != 3) throw std::runtime_error("Usage: sweep S N (S must be a multiple of 16)");
    const int S = std::stoi(argv[1]), N = std::stoi(argv[2]);
    if (N < 1 || S < 64 || S % 16 != 0 || N > 10000 || S > 20000000 ||
        1LL * S * (N + 1) > 2200000000LL)
        throw std::runtime_error("Bad range");
    std::vector<std::vector<Byte>> history(N + 1, std::vector<Byte>(S));
    auto k = paths(std::max(168, N));
    std::vector<Mask> column(N + 1);
    std::vector<Byte> a(N + 1);
    std::array<std::array<Word, bits>, 73> recent{};
    for (int t = 1; t <= 72; ++t)
        for (int v = 0; v < bits; ++v) {
            recent[t][v] = Word{1} << ((v ^ k[t - 1]) % 64);
            if (t > 1) recent[t][v] |= Word{1} << ((v ^ k[t - 2]) % 64);
        }
    for (int s = 0; s < S; ++s) {
        // Values below base are ALL present by detaching the tail
        // and leaving r spokes for each r<base. XOR by k[n-1]<16
        // permutes each aligned group of 16.
        int base = s - s % 16;
        std::array<Mask, 12> old{};
        bool used[12][bits]{};
        a[0] = static_cast<Byte>(s - base);
        for (int n = 1; n <= N; ++n) {
            Mask &prev = column[n];
            if (s && s % 16 == 0) prev.slide();
            prev.put((s - base) ^ k[n - 1]);
            if (n >= 73) {
                int i = n - 73, v = a[i];
                if (!used[i % 12][v]) {
                    used[i % 12][v] = true;
                    for (int r = 0; r < 12; ++r) {
                        old[(i + r + 1) % 12].put(v ^ k[72 + r]);
                        old[(i + r + 2) % 12].put(v ^ k[72 + r]);
                    }
                }
            }
            Mask m = prev;
            m.unite(old[n % 12]);
            for (int t = 1; t <= std::min(n, 72); ++t) {
                unsigned v = a[n - t];
                m.x[v / 64] |= recent[t][v];
            }
            a[n] = m.mex();
            prev.put(a[n]);
        }
        for (int n = 0; n <= N; n++) {
            if (!s && a[n] != k[n]) throw std::runtime_error("Path disagreement");
            if (a[n] + 7 < s % 16 || a[n] > n + s % 16)
                throw std::runtime_error("Displacement error");
            if (a[n] + 7 - s % 16 >= 256) throw std::runtime_error("Increase history width");
            history[n][s] = static_cast<Byte>(a[n] + 7 - s % 16);
        }
        if ((s + 1) % 65536 == 0) std::cerr << s + 1 << " rows done." << std::endl;
    }

    int L = 16, T = 0;
    std::cout << "length period onset minimum maximum missing joint cutoff\n";
    std::vector<int> border(S);
    for (int n = 0; n <= N; n++) {
        auto &v = history[n];
        // Reverse prefix function. Stop when a suffix containing two
        // identical periods and n further entries has been found.
        int d = 0;
        for (int i = 1; i < S; ++i) {
            int j = border[i - 1];
            while (j > 0 && v[S - 1 - i] != v[S - 1 - j]) j = border[j - 1];
            if (v[S - 1 - i] == v[S - 1 - j]) ++j;
            border[i] = j;
            int p = i + 1 - j;
            if (i + 1 >= 2 * p + n && i + 1 >= L + n + p) {
                d = p;
                break;
            }
        }
        if (!d) {
            std::cerr << "No candidate for length " << n << std::endl;
            return 2;
        }
        int onset = S - d;
        while (onset > 0 && v[onset - 1] == v[onset + d - 1]) --onset;
        long long P = std::lcm((long long)d, (long long)L);
        T = std::max(T, onset);
        if (T + P + n > S) {
            std::cerr << "Insufficient coverage at length " << n << ", onset " << T << ", period "
                      << P << std::endl;
            return 2;
        }
        L = int(P);
        // Every length through n has a displacement period dividing L
        // on [T,S). Entries before T have value at most T-1+n.
        // Therefore the caches at S-L and S coincide.
        auto mm = std::minmax_element(v.begin(), v.end());
        long long sum = 0;
        for (int t = S - d; t < S; ++t) sum += int(v[t]) - 7;
        if (sum < 0 || sum % d || sum / d > n) throw std::runtime_error("Bad average");
        std::cout << n << ' ' << d << ' ' << onset << ' ' << int(*mm.first) - 7 << ' '
                  << int(*mm.second) - 7 << ' ' << sum / d << ' ' << L << ' ' << T << '\n';
    }
    return 0;
} catch (const std::exception &e) {
    std::cerr << e.what() << "\n";
    return 1;
}
