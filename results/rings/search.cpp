// Find the least period without looking up any proposed answer.
// Compile as C++20 with optimization. ./search 4 10 checks capacities 4..10.
// Unlike periods.cpp this program uses the four inclusion inequalities.
// It stores one bit per answer, so allow about 130 MB for capacity 23.

#include <algorithm>
#include <array>
#include <bit>
#include <chrono>
#include <cstdint>
#include <iostream>
#include <stdexcept>
#include <string>
#include <vector>

namespace {
using Integer = std::uint64_t;
struct Type {
    int a, b, c;  // sizes of the two sets and their intersection
    Type exchange() const { return {b,a,c}; }
    Type reverse(int m) const { return {a,m-b,a-c}; }
    bool inside(Type t) const {
        return a<=t.a && b<=t.b && c<=t.c && a+b-c<=t.a+t.b-t.c;
    }
};

template<int N>
struct Mask {
    std::array<Integer,N> data{};
    void set(int i) { data[i/64] |= Integer{1} << (i%64); }
    void remove(const Mask& s) {
        for (int i=0; i<N; ++i) data[i] &= ~s.data[i];
    }
    bool has(int i) const { return (data[i/64] >> (i%64)) & 1; }
};

Integer least_period(const std::vector<bool>& word) {
    const Integer size = word.size();
    Integer answer = size, rest = size;
    const auto repeats = [&](Integer shift) {
        for (Integer i=shift; i<size; ++i)
            if (word[i] != word[i-shift]) return false;
        return true;
    };
    for (Integer f=2; rest>1; ++f) {
        if (f>rest/f) f=rest;
        if (rest%f) continue;
        do { rest /= f; } while (rest%f==0);
        while (answer%f==0 && repeats(answer/f)) answer /= f;
    }
    return answer;
}

template<int N>
void search(int m, Integer limit, const std::vector<Type>& types) {
    using Set = Mask<N>;
    const auto start = std::chrono::steady_clock::now();
    const int n = static_cast<int>(types.size());
    if (n>64*N) throw std::runtime_error("Too many types for this word size");
    std::vector<int> diagonal, left, middle{n-1}, right;
    Set universe;
    std::vector<Set> up(n), mixed(n), down(n);
    for (int i=0; i<n; ++i) {
        const auto x = types[i];
        if (x.a==x.b && x.b==x.c) diagonal.push_back(i);
        if (!x.c && x.a+x.b==m) left.push_back(i);
        universe.set(i);
        for (int j=0; j<n; ++j) {
            auto y = types[j];
            if (x.inside(y) || x.inside(y.exchange())) {
                up[i].set(j);
                down[j].set(i);
            }
            auto a=x.reverse(m), b=y.reverse(m), c=y.exchange().reverse(m);
            if (a.inside(b) || b.inside(a) || a.inside(c) || c.inside(a))
                mixed[i].set(j);
        }
    }
    std::reverse(left.begin(),left.end());
    const auto original = left;
    std::vector<bool> word{m==1};
    for (Integer d=1; d<=limit; ++d) {
        Set live = universe;
        for (int i : left) live.remove(up[i]);
        for (int i : middle) live.remove(mixed[i]);

        // A single occupied room can only be raised along the diagonal.
        bool win = live.has(diagonal[0]);
        if (win) {
            for (int i=1; i<m; ++i) {
                if (live.has(diagonal[i])) {
                    win = false;
                    break;
                }
            }
        }
        // Strict enlargement increases lexicographic order on sorted sizes.
        right.clear();
        for (int k=N-1; k>=0; --k) {
            while (live.data[k]) {
                int i = k*64+63-std::countl_zero(live.data[k]);
                right.push_back(i);
                live.remove(down[i]);
            }
        }
        left.swap(middle);
        middle.swap(right);
        if (middle.size()==1 && middle.front()==n-1 && left==original) {
            if (word.front()!=win) throw std::runtime_error("Mismatch on return");
            auto p = least_period(word);
            const double seconds = std::chrono::duration<double>(
                std::chrono::steady_clock::now()-start).count();
            std::cout << m << " " << p << " " << std::count(word.begin(),word.begin()+p,true)
                      << "  (frame " << d << ", " << seconds << "s)" << std::endl;
            return;
        }
        word.push_back(win);
    }
    throw std::runtime_error("Step limit reached without a return");
}

void run(int m, Integer limit) {
    std::vector<Type> types;
    for (int a=1; a<=m; ++a)
        for (int b=a; b<=m; ++b)
            for (int c=std::max(a+b-m,0); c<=a; ++c)
                types.push_back({a,b,c});
    const auto n = types.size();
    if (n<=256) search<4>(m,limit,types);
    else if (n<=512) search<8>(m,limit,types);
    else if (n<=768) search<12>(m,limit,types);
    else if (n<=1024) search<16>(m,limit,types);
    else if (n<=1280) search<20>(m,limit,types);
    else if (n<=1536) search<24>(m,limit,types);
    else throw std::runtime_error("Unsupported capacity");
}
}  // namespace

int main(int argc, char** argv) try {
    int lo = argc>1 ? std::stoi(argv[1]) : 1;
    int hi = argc>2 ? std::stoi(argv[2]) : (argc>1 ? lo : 20);
    Integer limit = argc>3 ? std::stoull(argv[3]) : 2000000000;
    if (argc>4 || lo<1 || lo>hi || hi>24 || limit>2000000000 || !limit)
        throw std::runtime_error("Usage: search [first [last [limit]]], capacities 1..24, limit 1..2000000000");
    for (int m=lo; m<=hi; ++m) run(m, limit);
    return 0;
} catch (const std::exception& e) {
    std::cerr << "FAIL: " << e.what() << std::endl;
    return 1;
}
