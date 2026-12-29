// Independent check of the proposed periods in periods.txt, using C++20.
// Usage: ./periods [first_capacity [last_capacity]]  (default 1 through 20)
// For each capacity we verify a full return and the exact count of wins.
// To rule out every shorter period we exhibit a mismatch at every shift
// P/q where q is prime and divides P. A 4096-position sample suffices for
// the witnesses in the table. A missing witness would FAIL the check.
//
// This program constructs inclusions directly by changing one label at
// a time. It does not use the inequalities in the Python solver.

#include <algorithm>
#include <array>
#include <bit>
#include <chrono>
#include <cstdint>
#include <fstream>
#include <iostream>
#include <numeric>
#include <stdexcept>
#include <string>
#include <vector>

namespace {
using Word = std::uint64_t;
using Id = std::uint16_t;
using Group = std::array<int, 4>;  // Neither, left only, right only, both.

void require(bool ok, const char* message) {
    if (!ok) throw std::runtime_error(message);
}

template<int N>
struct Bits {
    std::array<Word,N> v{};
    void set(int i) { v[i/64] |= Word{1} << (i%64); }
    bool has(int i) const { return (v[i/64] >> (i%64)) & 1; }
    void remove(const Bits& b) {
        for (int i = 0; i < N; ++i) v[i] &= ~b.v[i];
    }
    bool intersects(const Bits& b) const {
        Word result = 0;
        for (int i = 0; i < N; ++i) result |= v[i] & b.v[i];
        return result != 0;
    }
};

struct Types {
    int m, base;
    std::vector<Group> labels;
    std::vector<int> index;
    std::vector<int> both;
    std::vector<Id> splits;

    int key(const Group& x) const {
        return (x[3]*base + std::min(x[1],x[2]))*base + std::max(x[1],x[2]);
    }

    explicit Types(int seats) : m(seats), base(m+1), index(base*base*base,-1), both(m+1,-1) {
        // Higher total occupancy comes first. Keep only one orientation.
        for (int sum = 2*m; sum >= 2; --sum) {
            for (int i = 1; i <= m && 2*i <= sum; ++i) {
                int j = sum-i;
                if (j > m) continue;
                for (int shared = 0; shared <= i; ++shared) {
                    Group x{m-sum+shared, i-shared, j-shared, shared};
                    if (x[0] < 0) continue;
                    const int id = static_cast<int>(labels.size());
                    if (i == shared && j == shared) both[i] = id;
                    if (!x[0] && !shared) splits.push_back(static_cast<Id>(id));
                    index.at(key(x)) = id;
                    labels.push_back(x);
                }
            }
        }
        require(both[m] == 0, "Unexpected first state");
    }

    // Enumerate all oriented assignments obtained by either adding a
    // label at either end, or adding at the left and removing at the right.
    template<class Visit>
    void walk(bool mixed, Visit accept) const {
        std::vector<Group> queue;
        std::vector<int> marks(index.size(),-1);
        int generation = 0;
        for (int id = 0; id < static_cast<int>(labels.size()); ++id) {
            for (int flip = 0; flip != 2; ++flip) {
                Group source = labels[id];
                if (flip) std::swap(source[1],source[2]);
                queue.clear();
                ++generation;
                const auto add = [&](const Group& x) {
                    if (x[1]+x[3] == 0 || x[2]+x[3] == 0) return;
                    int k = (x[1]*base+x[2])*base+x[3];
                    if (marks[k] == generation) return;
                    marks[k] = generation;
                    queue.push_back(x);
                };
                add(source);
                for (std::size_t i = 0; i < queue.size(); ++i) {
                    Group x = queue[i];
                    int reached = index.at(key(x));
                    require(reached >= 0, "Missing orbit");
                    accept(id,reached);
                    const auto move = [&](int from, int to) {
                        if (!x[from]) return;
                        Group y = x;
                        --y[from];
                        ++y[to];
                        add(y);
                    };
                    move(0,1);
                    move(2,3);
                    if (mixed) {
                        move(2,0);
                        move(3,1);
                    } else {
                        move(0,2);
                        move(1,3);
                    }
                }
            }
        }
    }
};

struct Test {
    std::uint64_t prime, shift, witness = 0;
    bool before = false, after = false;
};

std::vector<Test> tests(std::uint64_t p) {
    std::vector<Test> result;
    auto rest = p;
    for (std::uint64_t f = 2; f <= rest/f; ++f) {
        if (rest % f) continue;
        result.push_back({f,p/f});
        do { rest /= f; } while (rest % f == 0);
    }
    if (rest != 1) result.push_back({rest,p/rest});
    return result;
}

template<int N>
void check(const Types& t, std::uint64_t p, std::uint64_t expected) {
    using Mask = Bits<N>;
    const auto begin = std::chrono::steady_clock::now();
    const int count = static_cast<int>(t.labels.size());
    require(count <= N*64, "Bit set too small");
    std::vector<Mask> up(count), down(count), cross(count);
    Mask all, larger;
    for (int i = 0; i < count; ++i) all.set(i);
    for (int k = 2; k <= t.m; ++k) larger.set(t.both[k]);
    t.walk(false,[&](int i, int j){
        require(j <= i, "Inconsistent inclusion order");
        up[i].set(j);
        down[j].set(i);
    });
    t.walk(true,[&](int i, int j){ cross[i].set(j); });
    for (int i = 0; i < count; ++i) {
        for (int j = 0; j < count; ++j)
            require(cross[i].has(j) == cross[j].has(i), "Asymmetric mixed relation");
    }

    // Order and contents must both agree on return. The initial pair
    // of antichains represents the disjoint partitions and the full pair.
    std::vector<Id> left = t.splits, mid{0}, right;
    std::array<bool,4096> sample{};
    sample[0] = t.m == 1;
    auto targets = tests(p);
    // A window is examined only at the shifts we need, independently
    // of the size of the period. No large list of past states is stored.
    std::sort(targets.begin(),targets.end(),[](const Test& a, const Test& b) {
        return a.shift < b.shift;
    });
    std::size_t start = 0;
    std::uint64_t wins = 0;
    for (std::uint64_t d = 1; d <= p; ++d) {
        Mask live = all;
        for (Id i : mid) live.remove(cross[i]);
        for (Id i : left) live.remove(up[i]);
        const bool win = live.has(t.both[1]) && !live.intersects(larger);
        wins += win;
        if (d < sample.size()) sample[d] = win;
        while (start < targets.size() && targets[start].witness) ++start;
        for (std::size_t i = start; i < targets.size() && targets[i].shift <= d; ++i) {
            auto& q = targets[i];
            if (q.witness) continue;
            const auto j = d-q.shift;
            require(j < sample.size(), "Need a larger witness sample");
            if (sample[j] != win) {
                q.witness = j+1;
                q.before = sample[j];
                q.after = win;
            }
        }

        // Extract every inclusion-maximal member, largest sizes first.
        right.clear();
        for (int i = 0; i < N; ++i) {
            while (live.v[i]) {
                auto j = 64*i+std::countr_zero(live.v[i]);
                right.push_back(static_cast<Id>(j));
                live.remove(down[j]);
            }
        }
        left.swap(mid);
        mid.swap(right);
        const bool returned = mid.size() == 1 && mid[0] == 0 && left == t.splits;
        require(returned == (d == p), "The initial state returns at a different step");
        if (returned) require(win == sample[0], "The answer at one room did not repeat");
    }
    require(wins == expected, "Wrong number of opening wins");
    const double seconds = std::chrono::duration<double>(
        std::chrono::steady_clock::now()-begin).count();
    for (const auto& q : targets) require(q.witness != 0, "A shorter period is possible");
    std::cout << "m=" << t.m << " period=" << p << " wins=" << wins << "  ";
    for (const auto& q : targets) {
        std::cout << q.witness << "/" << q.witness+q.shift << "="
                  << q.before << q.after << " ";
    }
    std::cout << "(" << seconds << "s)" << std::endl;
}

void run(int m, std::uint64_t p, std::uint64_t w) {
    Types t(m);
    auto n = t.labels.size();
    if (n<=256) check<4>(t,p,w);
    else if (n<=512) check<8>(t,p,w);
    else if (n<=768) check<12>(t,p,w);
    else if (n<=1024) check<16>(t,p,w);
    else if (n<=1088) check<17>(t,p,w);
    else if (n<=1280) check<20>(t,p,w);
    else if (n<=1408) check<22>(t,p,w);
    else check<24>(t,p,w);
}
}  // namespace

int main(int argc, char** argv) try {
    int first = argc<2 ? 1 : std::stoi(argv[1]);
    int last = argc<2 ? 20 : (argc<3 ? first : std::stoi(argv[2]));
    require(argc<=3 && 1<=first && first<=last && last<=24, "Use capacities in [1,24]");
    std::ifstream file("periods.txt");
    for (int m = 1; m <= 24; ++m) {
        int row;
        std::uint64_t p, w;
        require(static_cast<bool>(file >> row >> p >> w), "Missing periods.txt entry");
        require(m == row && 1 < p && p <= 2000000000 && w <= p, "Bad period entry");
        if (first <= m && m <= last) run(m,p,w);
    }
    return 0;
} catch (const std::exception& e) {
    std::cerr << "FAIL: " << e.what() << std::endl;
    return 1;
}
