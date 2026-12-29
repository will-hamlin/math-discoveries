// Regenerate the proposed table without taking a previous table as input.
// Build as C++20 with optimization. Run ./discover > candidate.txt
// This is a finite search and a guess. Use verify.py or Lean to prove it.

#include <algorithm>
#include <array>
#include <cstdint>
#include <iostream>
#include <stdexcept>
#include <unordered_map>
#include <vector>

namespace {
using Id = std::uint32_t;
using Pair = std::uint64_t;
using Node = std::array<Id, 9>;       // eight children and an acceptance bit
using Debts = std::array<Id, 16>;     // one bit for the first column, three for the last
using Key = std::array<Id, 18>;

struct Hash {
    Pair operator()(Pair x) const {
        x ^= x >> 30;
        x *= 0xbf58476d1ce4e5b9ULL;
        x ^= x >> 27;
        x *= 0x94d049bb133111ebULL;
        return x ^ (x >> 31);
    }
    template<std::size_t N>
    Pair operator()(const std::array<Id, N>& a) const {
        Pair h = 1099511628211ULL;
        for (Id x : a) h = (h ^ x) * 0x9e3779b97f4a7c15ULL;
        return (*this)(h);
    }
};

bool subset(Id a, Id b) { return (a & b) == a; }
Id vertical(Id x) { return (x | (x >> 1) | (x << 1)) & 7; }

// With a nonempty first column at most one color can be missing.
Id covers_missing(Id first, Id x) { return (x & ~vertical(first)) != 0; }

struct Search {
    std::vector<Node> nodes;
    std::unordered_map<Node, Id, Hash> ids;
    std::unordered_map<Pair, Id, Hash> unions, shortened;
    std::unordered_map<Key, Id, Hash> computed;

    Id store(Node row) {
        if (nodes.size() >= 50000000) throw std::runtime_error("Node limit reached");
        auto [it, fresh] = ids.emplace(row, static_cast<Id>(nodes.size()));
        if (fresh) nodes.push_back(row);
        return it->second;
    }

    Search() {
        store({});                // 0 accepts no suffix
        Node empty{};
        empty[8] = 1;
        store(empty);             // 1 accepts only the empty suffix
    }

    // A node represents a set of words. Take the union of two such sets.
    Id unite(Id a, Id b) {
        if (!a || a == b) return b;
        if (!b) return a;
        if (a > b) std::swap(a, b);
        Pair tag = (Pair{a} << 32) | b;
        if (auto it = unions.find(tag); it != unions.end()) return it->second;
        Node out{};
        out[8] = nodes[a][8] | nodes[b][8];
        for (Id x = 0; x < 8; ++x) out[x] = unite(nodes[a][x], nodes[b][x]);
        Id k = store(out);
        unions.emplace(tag, k);
        return k;
    }

    bool accepts(Id first, Id last, Id breaks, const Debts& bad) const {
        if (breaks && !(last & first)) return false;
        for (Id edge = 0; edge <= covers_missing(first, last); ++edge)
            for (Id k = 0; k < 8; ++k)
                if (subset(k, first) && nodes[bad[8*edge + k]][8]) return false;
        return true;
    }

    // bad[e,k] contains the losing suffixes for strict alternative prefixes.
    // They still need the missing row at the seam if e = 1 and all rows
    // of k from the next original column. No move can use new neighbors.
    Id solve(Id length, Id first, Id last, Id breaks, bool single, const Debts& bad) {
        if (!length) return accepts(first, last, breaks, bad);
        Key key{};
        key[0] = first + 8*last + 64*breaks + 128*single;
        key[1] = length;
        std::copy(bad.begin(), bad.end(), key.begin()+2);
        if (auto it = computed.find(key); it != computed.end()) return it->second;

        Node row{};
        row[8] = accepts(first, last, breaks, bad);
        for (int j = 7; j >= 0; --j) {
            Id x = j;
            Id nb = breaks + (x && !(last & x));
            if (nb > 1) continue;
            Id prior[2]{};
            for (Id e = 0; e < 2; ++e) {
                Id z = (single && covers_missing(first, x)) ? 0 : e;
                for (Id k = x;; k = (k-1) & x) {
                    prior[z] = unite(prior[z], bad[8*e + k]);
                    if (!k) break;
                }
            }

            Debts next{};
            for (Id y = x; y < 8; ++y) {
                if (!subset(x, y)) continue;
                Id need = y & ~(last | vertical(x));
                // A strict superset y is larger than x, so its suffix
                // language has already been constructed in this loop.
                if (x != y) next[need] = unite(next[need], row[y]);
                for (Id e = 0; e < 2; ++e) {
                    Id& cell = next[8*e + need];
                    cell = unite(cell, nodes[prior[e]][y]);
                }
            }
            row[x] = solve(length-1, first, x, nb, false, next);
        }
        Id k = store(row);
        computed.emplace(key, k);
        return k;
    }

    Id sample(Id length) {
        Node start{};
        for (Id x = 7; x; --x) {
            Debts bad{};
            for (Id y = x+1; y < 8; ++y) {
                if (!subset(x, y)) continue;
                Id& cell = bad[8*covers_missing(x, y)];
                cell = unite(cell, start[y]);
            }
            start[x] = solve(length-1, x, x, 0, true, bad);
        }
        unions.clear();
        computed.clear();
        return store(start);
    }

    // Keep only the answers on suffixes of length at most k. Two
    // prefixes agreeing this far are guessed to agree forever.
    Id shorten(Id a, Id k) {
        if (!a) return 0;
        if (!k) return nodes[a][8];
        Pair tag = (Pair{k} << 32) | a;
        if (auto it = shortened.find(tag); it != shortened.end()) return it->second;
        Node row = nodes[a];
        for (Id x = 0; x < 8; ++x) row[x] = shorten(row[x], k-1);
        Id v = store(row);
        shortened.emplace(tag, v);
        return v;
    }

    void propose(Id start, Id k) {
        std::unordered_map<Id, Id> representative;
        std::vector<Id> queue;
        auto get = [&](Id j) {
            auto [it, fresh] = representative.emplace(shorten(j, k), static_cast<Id>(queue.size()));
            if (fresh) queue.push_back(j);
            return it->second;
        };
        get(start);
        for (std::size_t i = 0; i < queue.size(); ++i) {
            Node row = nodes[queue[i]];
            for (Id x = 0; x < 8; ++x) std::cout << get(row[x]) << " ";
            std::cout << row[8] << "\n";
        }
    }
};
}  // namespace

int main() try {
    Search game;
    game.propose(game.sample(62), 32);
    return 0;
} catch (const std::exception& e) {
    std::cerr << e.what() << "\n";
    return 1;
}
