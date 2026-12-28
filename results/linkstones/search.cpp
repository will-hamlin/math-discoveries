// Optional discovery program, C++20. Run without input on an ordinary 8 by 8 board.
// Writes a binary reply table on stdout. Both proof checkers work without this search.
#include <algorithm>
#include <bit>
#include <cstdint>
#include <cstdio>
#include <map>
#include <stdexcept>
#include <unordered_map>
#include <utility>
#include <vector>
#ifdef _WIN32
#include <fcntl.h>
#include <io.h>
#endif

using Mask = std::uint64_t;
using Pattern = std::pair<Mask, Mask>;

Mask near_cells(Mask a) {
    return (a << 8) | (a >> 8)
         | ((a & 0x7f7f7f7f7f7f7f7fULL) << 1)
         | ((a & 0xfefefefefefefefeULL) >> 1);
}

Mask first(Mask s) { return s & -s; }
Mask border(Mask w) { return near_cells(w) & ~w; }

Pattern trim(Mask w) {
    const Mask near = near_cells(w);
    return {w & near, border(w) & ~near_cells(w & ~near)};
}

// With no spare square, every playable square touches W. Conversely every
// neighbour of W outside W is playable. Thus W determines the entire position.
//
// Return the set of newly exposed squares for a winning move, or 0 on a loss.
// A nonempty move from a position with no spare exposes at least one square.
std::unordered_map<Mask, Mask> cache;
Mask winning_exposure(Mask w);

Mask try_moves(Mask w, Mask undecided, Mask skipped, Mask exposed) {
    if (!undecided)
        return exposed && !winning_exposure(w ^ exposed) ? exposed : 0;

    const Mask bit = first(undecided);
    const Mask more = exposed | (near_cells(bit) & w);
    const Mask remaining = w ^ more;
    // Taking more squares cannot rescue a newly exposed or skipped square
    // with no remaining white neighbour. The opponent would have a spare.
    if (!((more | skipped) & ~near_cells(remaining))) {
        if (Mask answer = try_moves(w, undecided ^ bit, skipped, more))
            return answer;
    }
    if (more == exposed) return 0;  // Skipping this square would leave a spare.
    return try_moves(w, undecided ^ bit, skipped | bit, exposed);
}

Mask winning_exposure(Mask w) {
    if (!w) return 0;
    if (auto it = cache.find(w); it != cache.end()) return it->second;

    // Group white cells at distance one or two. Different groups neither
    // touch nor share a playable neighbour. One may move in any nonempty
    // selection of groups at once (the selective sum in the original paper).
    Mask component = first(w);
    for (;;) {
        const Mask d = near_cells(component);
        const Mask bigger = component | (w & (d | near_cells(d)));
        if (bigger == component) break;
        component = bigger;
    }
    Mask answer;
    if (component == w)
        answer = try_moves(w, trim(w).second, 0, 0);
    else
        answer = winning_exposure(component) | winning_exposure(w ^ component);
    cache.emplace(w, answer);
    return answer;
}

std::map<Pattern, std::vector<Mask>> evidence;

void collect(Mask w) {
    const Pattern q = trim(w);
    if (!q.second || evidence.contains(q)) return;
    auto &row = evidence[q];
    for (Mask m = q.second; m; m = (m - 1) & q.second) {
        Mask x = near_cells(m) & w;
        Mask v = w ^ x;
        Mask b = (border(w) ^ m) | x;
        if (b & ~near_cells(v)) continue;
        Mask y = winning_exposure(v);
        if (!y) throw std::logic_error("missing winning exposure");
        // The reply must take exactly the old playable squares that would
        // have no white neighbour left after exposing y.
        Mask reply = b & ~near_cells(v ^ y);
        if (!reply || (reply & ~trim(v).second) || (near_cells(reply) & v) != y)
            throw std::logic_error("bad reply");
        row.push_back(reply);
        collect(v ^ y);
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
    const Mask corner = 1;
    const Mask w = ~(corner | near_cells(corner));
    if (near_cells(corner) & ~near_cells(w)) throw std::logic_error("spare at start");
    cache.reserve(2400000);
    if (winning_exposure(w)) throw std::logic_error("corner is not winning");
    collect(w);
    std::vector<Pattern> ordered;
    for (const auto &[q, row] : evidence) ordered.push_back(q);
    std::sort(ordered.begin(), ordered.end(), [](Pattern a, Pattern b) {
        int i = std::popcount(a.first), j = std::popcount(b.first);
        return i == j ? a < b : i < j;
    });
    word(ordered.size());
    for (auto q : ordered) {
        const auto &row = evidence.at(q);
        word(q.first);
        word(q.second);
        word(row.size());
        for (auto answer : row) word(answer);
    }
    if (std::fflush(stdout) != 0) throw std::runtime_error("flush failed");
    std::fprintf(stderr, "A1 wins. Saved %zu patterns.\n", ordered.size());
}
