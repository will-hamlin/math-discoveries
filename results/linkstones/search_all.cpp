// Optional C++20 search for the table covering all 64 first moves.
// Outputs the decompressed openings.xz format to stdout. Uses about 0.8 GiB.
#include <algorithm>
#include <bit>
#include <cstdint>
#include <cstdio>
#include <map>
#include <stdexcept>
#include <ctime>
#include <utility>
#include <vector>
#ifdef _WIN32
#include <fcntl.h>
#include <io.h>
#endif

using Mask = std::uint64_t;
using Pattern = std::pair<Mask, Mask>;

Mask near_cells(Mask a) {
    return (a << 8) | (a >> 8) | ((a & 0x7f7f7f7f7f7f7f7fULL) << 1) |
           ((a & 0xfefefefefefefefeULL) >> 1);
}

Mask first(Mask s) { return s & -s; }

// Number reflections by bits. A forward map uses the diagonal first.
Mask swap_axes(Mask x) {
    Mask t;
    t = 0x0f0f0f0f00000000ULL & (x ^ (x << 28));
    x ^= t ^ (t >> 28);
    t = 0x3333000033330000ULL & (x ^ (x << 14));
    x ^= t ^ (t >> 14);
    t = 0x5500550055005500ULL & (x ^ (x << 7));
    return x ^ t ^ (t >> 7);
}
Mask mirror(Mask x) {
    x = ((x >> 1) & 0x5555555555555555ULL) | ((x & 0x5555555555555555ULL) << 1);
    x = ((x >> 2) & 0x3333333333333333ULL) | ((x & 0x3333333333333333ULL) << 2);
    return ((x >> 4) & 0x0f0f0f0f0f0f0f0fULL) | ((x & 0x0f0f0f0f0f0f0f0fULL) << 4);
}
Mask reverse_rows(Mask x) {
#ifdef _MSC_VER
    return _byteswap_uint64(x);
#else
    return __builtin_bswap64(x);
#endif
}
Mask back(Mask x, int id) {
    if (id & 1) x = mirror(x);
    if (id & 2) x = reverse_rows(x);
    if (id & 4) x = swap_axes(x);
    return x;
}
// Use the numerically largest W mask, breaking ties in this fixed order.
// Any equivalent B mask is transformed using the same symmetry.
int orient(Mask &w) {
    const Mask a = w, b = mirror(a), c = reverse_rows(a), d = reverse_rows(b);
    const Mask e = swap_axes(a), f = mirror(e), g = reverse_rows(e), h = reverse_rows(f);
    int id = 0;
    if (b > w) {
        w = b;
        id = 1;
    }
    if (c > w) {
        w = c;
        id = 2;
    }
    if (d > w) {
        w = d;
        id = 3;
    }
    if (e > w) {
        w = e;
        id = 4;
    }
    if (f > w) {
        w = f;
        id = 5;
    }
    if (g > w) {
        w = g;
        id = 6;
    }
    if (h > w) {
        w = h;
        id = 7;
    }
    return id;
}

Mask forward_bits(Mask v, int id) {
    if (id & 4) v = swap_axes(v);
    if (id & 1) v = mirror(v);
    if (id & 2) v = reverse_rows(v);
    return v;
}
int canon(Mask &w, Mask &p) {
    int a = orient(w);
    p = forward_bits(p, a);
    return a;
}

// Eviction only costs time. A hit requires equality of both full masks.
struct Entry {
    Mask w = 0, p = 0, best = 0;
};
constexpr int N = 25;
std::vector<Entry> cache;
size_t nodes = 0;
size_t slot(Mask w, Mask p) {
    w ^= p * 0x2545f4914f6cdd1dULL;
    w ^= w >> 30;
    w *= 0xbf58476d1ce4e5b9ULL;
    w ^= w >> 27;
    w *= 0x94d049bb133111ebULL;
    return w >> (64 - N);
}
// Remove isolated waiting cells and forbid any move exposing one.
Pattern reduce_state(Mask w, Mask b) {
    Mask near = near_cells(w);
    return {w & near, b & ~near_cells(w & ~near)};
}

// Components use W-W and W-B edges. Two B cells never unlock each other.
Pattern component(Mask w, Mask p) {
    Mask a = first(p), z = 0;
    for (;;) {
        Mask j = w & near_cells(a | z);
        Mask l = p & near_cells(j);
        if (j == z && a == l) return {j, l};
        a = l;
        z = j;
    }
}
Mask solve(Mask w, Mask b);

// Enumerate moves, using x for the waiting cells they already expose.
// skip records the cells deliberately left unplayed.
Mask branches(Mask w, Mask b, Mask active, Mask skip, Mask x) {
    if (!active) {
        if (!x) return 0;
        auto [t, u] = reduce_state(w ^ x, skip | x);
        return solve(t, u) ? 0 : b ^ skip;
    }
    Mask bit = first(active), rest = active ^ bit;
    Mask nx = x | (w & near_cells(bit));
    Mask touch = near_cells(w ^ nx);
    // If a newly exposed or skipped cell has no waiting neighbour left,
    // any superset also gives the other player a spare. All remaining cells
    // without such a neighbour must be played, so take them now.
    if (!((nx | skip) & ~touch)) {
        Mask m = branches(w, b, rest & touch, skip, nx);
        if (m) return m;
    }
    if (nx == x) return 0;
    return branches(w, b, rest, skip | bit, x);
}

Mask solve(Mask w, Mask b) {
    if (!b) return 0;
    int id = canon(w, b);
    Entry &e = cache[slot(w, b)];
    if (e.w == w && e.p == b) return back(e.best, id);
    ++nodes;
    auto [a, d] = component(w, b);
    Mask m;
    // The union of winning moves in the non-losing components is a win.
    // If there are none, every move has a winning reply.
    if (d == b)
        m = branches(a, d, d, 0, 0);
    else
        m = solve(a, d) | solve(w ^ a, b ^ d);
    e = {w, b, m};
    return back(m, id);
}

std::map<Pattern, std::vector<Mask>> rows;

Pattern after(Pattern p, Mask m) {
    auto [w, b] = p;
    if (!m || (m & ~b)) throw std::logic_error("illegal attempt");
    const Mask x = near_cells(m) & w;
    w ^= x;
    b = (b ^ m) | x;
    if (b & ~near_cells(w)) return {~Mask(0), ~Mask(0)};
    return reduce_state(w, b);
}

// This second pass records just the evidence needed from the ten roots.
void collect(Pattern q) {
    canon(q.first, q.second);
    if (!q.second || rows.contains(q)) return;
    const auto [w, b] = q;
    auto &row = rows[q];
    const auto [a, d] = component(w, b);
    if (a != w || d != b) {
        collect({a, d});
        collect({w ^ a, b ^ d});
        return;
    }
    for (Mask m = b; m; m = (m - 1) & b) {
        const auto child = after(q, m);
        if (child.second == ~Mask(0)) continue;
        const Mask reply = solve(child.first, child.second);
        if (!reply) throw std::logic_error("missing reply");
        const auto dest = after(child, reply);
        if (dest.second == ~Mask(0)) throw std::logic_error("bad reply");
        row.push_back(reply);
        collect(dest);
    }
}

void word(Mask x) {
    for (int i = 0; i < 8; ++i) {
        if (std::putchar(int(x & 255)) == EOF) throw std::runtime_error("write failed");
        x >>= 8;
    }
}

int main() {
#ifdef _WIN32
    _setmode(_fileno(stdout), _O_BINARY);
#endif
    cache.resize(1ULL << N);
    std::vector<Pattern> roots;
    for (int y = 0; y < 4; ++y)
        for (int x = y; x < 4; ++x) {
            const Mask opening = Mask(1) << (8 * y + x);
            const Mask b = near_cells(opening);
            const auto q = reduce_state(~(opening | b), b);
            const Mask m = solve(q.first, q.second);
            roots.push_back(m ? after(q, m) : q);
            std::fprintf(stderr, "%c%d %s answer=%016llx nodes=%zu time=%.2f s\n", 'A' + x,
                         y + 1, m ? "loss" : "win ", static_cast<unsigned long long>(m), nodes,
                         double(clock()) / CLOCKS_PER_SEC);
        }
    for (auto p : roots)
        collect(p);
    std::vector<Pattern> ordered;
    for (const auto &[q, row] : rows)
        ordered.push_back(q);
    // Every split or two-turn continuation has a strictly smaller region.
    std::sort(ordered.begin(), ordered.end(), [](Pattern a, Pattern b) {
        const int i = std::popcount(a.first | a.second);
        const int j = std::popcount(b.first | b.second);
        return i == j ? a < b : i < j;
    });
    word(ordered.size());
    for (auto q : ordered) {
        const auto &row = rows.at(q);
        word(q.first);
        word(q.second);
        word(row.size());
        for (auto reply : row)
            word(reply);
    }
    if (std::fflush(stdout)) throw std::runtime_error("flush failed");
    std::fprintf(stderr, "Saved %zu patterns.\n", ordered.size());
}
