// A second census: grow actual unrooted trees a leaf at a time and play on bit sets.
// C++20, no graph package.  A 32-bit balanced-parenthesis word holds 16 vertices.
#include <algorithm>
#include <array>
#include <bit>
#include <cassert>
#include <cstdint>
#include <iostream>
#include <string>
#include <unordered_map>
#include <vector>
using namespace std;
using Word = uint32_t;
using Tree = array<Word, 16>;

struct Code {
    Word bits;
    int length;
    bool operator<(const Code &other) const { return bits < other.bits; }
};

// A leading 1, the children in sorted order, a closing 0.
// A word always begins with 1, so different lengths have distinct encodings.
Code rooted(const Tree &a, int v, int prev) {
    Word nb = a[v] & ~(prev < 0 ? 0U : 1U << prev);
    array<Code, 16> children;
    int k = 0;
    for (; nb; nb &= nb - 1) children[k++] = rooted(a, countr_zero(nb), v);
    sort(children.begin(), children.begin() + k);
    Word out = 1;
    int len = 2;
    for (int j = 0; j < k; ++j) {
        out = (out << children[j].length) | children[j].bits;
        len += children[j].length;
    }
    return {out << 1, len};
}

Word key(const Tree &a, int n) {
    Word least = UINT32_MAX;
    for (int i = 0; i < n; ++i) least = min(least, rooted(a, i, -1).bits);
    return least;
}

uint64_t positions = 0, turns = 0;

struct Game {
    array<signed char, 65536> table;
    const Tree &g;

    explicit Game(const Tree &a, int n) : g(a) {
        fill_n(table.begin(), 1 << n, static_cast<signed char>(-1));
    }

    int score(Word p) {
        if (table[p] >= 0) return table[p];
        ++positions;
        Word f = 0, used = 0;
        for (Word a = p; a; a &= a - 1) f |= g[countr_zero(a)];
        f &= ~p;
        for (Word t = f; t; t = (t - 1) & f) {
            ++turns;
            used |= 1U << score(p | t);
        }
        table[p] = static_cast<signed char>(countr_one(used));
        return table[p];
    }

    int value(int n) {
        Word used = 0;
        for (int i = 0; i < n; ++i) used |= 1U << score(1U << i);
        return countr_one(used);
    }
};

int main() {
    unordered_map<Word, Tree> level;
    level.emplace(2U, Tree{});
    for (int n = 1; n <= 16; ++n) {
        array<int, 17> all{}, thin{};
        for (const auto &[unused, a] : level) {
            Game game(a, n);
            int v = game.value(n);
            ++all.at(v);
            if (all_of(a.begin(), a.end(), [](Word x) { return popcount(x) <= 3; })) ++thin.at(v);
        }
        for (const auto &row : {all, thin}) {
            cout << n;
            for (int i = 0; i <= 8; ++i) cout << ' ' << row[i];
            cout << '\n';
            for (int i = 9; i <= 16; ++i)
                if (row[i]) return 2;
        }
        cout.flush();
        if (n == 16) break;
        unordered_map<Word, Tree> after;
        for (const auto &[unused, a] : level)
            for (int i = 0; i < n; ++i) {
                Tree b = a;
                b[i] |= 1U << n;
                b[n] = 1U << i;
                after.emplace(key(b, n + 1), b);
            }
        level.swap(after);
    }
    cerr << positions << " marked sets and " << turns << " moves.\n";
}
