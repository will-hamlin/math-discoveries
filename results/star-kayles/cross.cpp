// C++20. Read a proposed answer and check it in increasing order of
// tail length. Unlike bands.cpp this uses a single exact convolution
// with ordinary Kayles and reuses the previous column of that convolution.
#include <algorithm>
#include <array>
#include <bit>
#include <cstdint>
#include <fstream>
#include <iostream>
#include <numeric>
#include <stdexcept>
#include <string>
#include <vector>

using Word = std::uint64_t;
using Value = std::uint16_t;
constexpr int max_s = 4096;
constexpr int span = 256;
using Local = std::array<Word,span/64>;
using Previous = std::array<Word,max_s/64+span/64>;

void check(bool h, const char* msg) {
    if (!h) throw std::runtime_error(msg);
}

template<class T>
void insert(T& mask, int v) { mask[v/64] |= Word{1} << (v%64); }

struct History {
    int s, d, a, expect_min, expect_max, limit;
    int low, high, before=-1;
    std::vector<Value> cycle;
    std::array<Value,72> memory{};
    Local previous{};
    std::array<Local,12> mature{};
    std::array<Local,12> added{};

    void record(int n, int v) {
        low=std::min(low,v);
        high=std::max(high,v);
        if (n==a-1) before=v;
        if (n>=a) {
            if (n<a+d) cycle[n%d]=static_cast<Value>(v);
            else check(cycle[n%d]==v,"Shift failed");
        }
        memory[n%72]=static_cast<Value>(v);
    }

    void certify() const {
        check(low==expect_min && high==expect_max,"Wrong range");
        if (a>0) check(before!=cycle[(a-1)%d],"Onset starts earlier");
        // Exclude d/q as a period for every prime factor q of d.
        int x=d;
        for (int q=2; x>1; ++q) if (x%q==0) {
            int j=0;
            while (j<d && cycle[j]==cycle[(j+d/q)%d]) ++j;
            check(j<d,"Period is not minimal");
            while (x%q==0) x/=q;
        }
    }

    int compute(int n, const Previous& center, const std::vector<int>& path) {
        if (n>limit) return cycle[n%d];
        // H(m) = {g_s(i) XOR K(j) : i+j=m}. The two tail moves
        // contribute H(n-1) and H(n-2). Each row keeps 72 values.
        const int base=64*(s/64);
        const int m=n-1;
        if (m>=71) {
            int i=m-71, x=memory[i%72]-base;
            Word flag=Word{1}<<(x%64);
            auto& v=added[i%12][x/64];
            if (!(v&flag)) {
                v |= flag;
                for (int j=71; j<83; ++j) insert(mature[(i+j)%12],x^path[j]);
            }
        }
        Local h=mature[m%12];
        for (int j=0; j<=std::min(m,70); ++j)
            insert(h,(memory[(m-j)%72]-base)^path[j]);
        int answer=-1;
        for (int w=0; w<span/64; ++w) {
            Word options=center[s/64+w] | previous[w] | h[w];
            if (~options) {
                answer=base+64*w+std::countr_one(options);
                break;
            }
        }
        check(answer>=base && answer<base+span,"Increase local capacity");
        previous=h;
        record(n,answer);
        if (n==limit) certify();
        return answer;
    }
};

int main(int argc,char** argv) try {
    std::ifstream in(argc>1 ? argv[1] : "periods.txt");
    std::string header;
    std::getline(in,header);
    if (!header.empty() && header.back()=='\r') header.pop_back();
    check(header=="spokes period onset minimum maximum","Missing or invalid table");
    std::vector<History> rows;
    rows.reserve(max_s+1);
    int A=71,P=12;
    for (int s=0; s<=max_s; ++s) {
        rows.emplace_back();
        auto& h=rows.back();
        check(bool(in>>h.s>>h.d>>h.a>>h.expect_min>>h.expect_max),"Short table");
        check(h.s==s && h.a>=0 && h.a<=1000000 && h.d>0 && h.d<=100000,
              "Bad row");
        A=std::max(A,h.a);
        auto p=std::lcm(static_cast<long long>(P),static_cast<long long>(h.d));
        check(p<=100000,"Unexpected joint period");
        P=static_cast<int>(p);
        h.limit=A+2*P+73;
        h.cycle.resize(h.d);
        h.low=h.high=s;
        h.record(0,s);
    }
    std::string extra;
    check(!(in>>extra),"Extra table data");
    int N=rows.back().limit;
    // Direct ordinary-path recurrence, independent of the proposed rows.
    std::vector<int> k(N+1);
    for (int n=1; n<=N; ++n) {
        if (n>190) { k[n]=k[n-12]; continue; }
        std::array<bool,16> forbidden{};
        for (int i=0; i<n; ++i) {
            forbidden[k[i]^k[n-i-1]]=true;
            if (i+2<=n) forbidden[k[i]^k[n-i-2]]=true;
        }
        int v=0;
        while (v<16 && forbidden[v]) ++v;
        check(v<=8 && (n<83 || v==k[n-12]),"Path failed");
        k[n]=v;
    }
    for (int n=1; n<=N; ++n) {
        Previous center{};
        for (auto& row : rows) {
            insert(center,row.s^k[n-1]);
            // At each word boundary verify that every lower word
            // has already been filled by moves at the center.
            if (row.s && row.s%64==0)
                check(~center[row.s/64-1]==0,"Unfilled word below base");
            int v=row.compute(n,center,k);
            if (!row.s) check(v==k[n],"Row zero disagrees");
            insert(center,v);
        }
    }
    std::cout << "Verified rows 0 through " << max_s << ", common period "
              << P << ", latest onset " << A << ", last test length " << N << ".\n";
    return 0;
} catch (const std::exception& e) {
    std::cerr << e.what() << "\n";
    return 1;
}
