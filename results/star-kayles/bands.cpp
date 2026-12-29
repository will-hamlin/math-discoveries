// C++20. Calculate the exact initial segment and prove a proposed common
// period for all rows 0..M. No input table is required.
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
constexpr int bits = 192;

struct Mask {
    Word x[bits/64]{};
    void put(int i) { x[i/64] |= Word{1} << (i%64); }
    void unite(const Mask& m) {
        for (int w=0; w<bits/64; ++w) x[w] |= m.x[w];
    }
    void slide() {
        for (int w=0; w+1<bits/64; ++w)
            x[w] = (x[w] >> 16) | (x[w+1] << 48);
        x[bits/64-1] >>= 16;
    }
    Byte mex() const {
        for (int w=0; w<bits/64; ++w)
            if (~x[w]) return static_cast<Byte>(64*w+std::countr_one(x[w]));
        throw std::runtime_error("Increase mask capacity");
    }
};

// Direct play on an ordinary path. Checking 168 entries suffices
// for period 12 from 71 by the split argument in the proof.
std::vector<Byte> paths(int N) {
    std::vector<Byte> k(N+1);
    for (int n=1; n<=168; ++n) {
        Mask m;
        for (int d=1; d<=2; ++d)
            for (int i=0; i+d<=n; ++i) m.put(k[i]^k[n-d-i]);
        k[n] = m.mex();
        if (k[n]>8 || (n>=83 && k[n]!=k[n-12]))
            throw std::runtime_error("Path check failed");
    }
    for (int n=169; n<=N; ++n) k[n]=k[n-12];
    return k;
}

// Minimal period of the infinite repetition of the final P letters.
// A smaller period must divide P.
int shortest(const std::vector<Byte>& a, int P) {
    for (int d=1; d<P; ++d)
        if (P%d==0 && std::equal(a.end()-P,a.end()-d,a.end()-P+d)) return d;
    return P;
}

int main(int argc,char** argv) try {
    if (argc!=4) throw std::runtime_error("Usage: bands M N P");
    const int M=std::stoi(argv[1]), N=std::stoi(argv[2]), P=std::stoi(argv[3]);
    if (M<0 || M>1000000 || P<=0 || P%12 || N<168 || N>5000000 ||
        2LL*P+73>N) throw std::runtime_error("Bad range or period");
    auto k=paths(N);
    std::vector<Mask> column(N+1);
    std::vector<Byte> a(N+1);
    std::array<std::array<Word,bits>,73> recent{};
    for (int t=1; t<=72; ++t) for (int v=0; v<bits; ++v) {
        recent[t][v]=Word{1} << ((v^k[t-1])%64);
        if (t>1) recent[t][v] |= Word{1} << ((v^k[t-2])%64);
    }
    std::cout << "spokes period onset minimum maximum\n";
    for (int s=0; s<=M; ++s) {
        // Values below base are ALL present by detaching the tail
        // and leaving r spokes for each r<base. XOR by k[n-1]<16
        // permutes each aligned group of 16.
        int base=s-s%16;
        std::array<Mask,12> old{};
        bool used[12][bits]{};
        a[0]=static_cast<Byte>(s-base);
        for (int n=1; n<=N; ++n) {
            Mask& prev=column[n];
            if (s && s%16==0) prev.slide();
            prev.put((s-base)^k[n-1]);
            if (n>=73) {
                int i=n-73, v=a[i];
                if (!used[i%12][v]) {
                    used[i%12][v]=true;
                    for (int r=0; r<12; ++r) {
                        old[(i+r+1)%12].put(v^k[72+r]);
                        old[(i+r+2)%12].put(v^k[72+r]);
                    }
                }
            }
            Mask m=prev;
            m.unite(old[n%12]);
            for (int t=1; t<=std::min(n,72); ++t) {
                unsigned v=a[n-t];
                m.x[v/64] |= recent[t][v];
            }
            a[n]=m.mex();
            prev.put(a[n]);
        }
        if (!s && k!=a) throw std::runtime_error("Path disagreement");
        int A=N-P;
        while (A>=0 && a[A]==a[A+P]) --A;
        ++A;
        if (A+2*P+73>N) {
            std::cerr << "No certificate at " << s << ", last failure at " << A-1 << "\n";
            return 2;
        }
        int d=shortest(a,P);
        int start=N-d;
        while (start>=0 && a[start]==a[start+d]) --start;
        ++start;
        if (start!=A) throw std::runtime_error("Onset mismatch");
        auto [lo,hi]=std::minmax_element(a.begin(),a.end());
        std::cout << s << ' ' << d << ' ' << start << ' ' << base+*lo << ' ' << base+*hi << '\n';
        if (s%128==0) std::cout.flush();
    }
    return 0;
} catch (const std::exception& e) {
    std::cerr << e.what() << "\n";
    return 1;
}
