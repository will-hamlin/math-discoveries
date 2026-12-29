// A bit per card. Enumerate every reachable position and every move on the cards.
// Solve the zero-coin and one-coin win/loss recurrences separately from mex.
#include <bit>
#include <cstdint>
#include <iostream>
#include <stdexcept>

namespace {
constexpr unsigned n = 9, cards = (1u << (n + 1)) - 1, limit = 1u << (2 * n + 1);
std::uint8_t value[limit], win0[limit], win1[limit];
unsigned written[n + 1], exposed[1u << (n + 1)];

void solve(int t, int j) {
    for (unsigned i = 0; i < n; i++) {
        const unsigned own = 1u << i;
        written[i + 1] = own | (own >> 1);
    }
    if (t >= 0) written[t + 1] |= 1u << j;
    for (unsigned m = 1; m <= cards; m++) {
        unsigned k = std::countr_zero(m);
        exposed[m] = exposed[m & (m - 1)] | (written[k] << (n + 1));
    }
    std::uint64_t states = 0, turns = 0;
    for (unsigned p = limit; p-- > 0;) {
        const unsigned visible = cards | exposed[p & cards];
        if (p & ~visible) continue;
        const unsigned ready = visible & ~p;
        unsigned options = 0, a = 0, b = 0;
        ++states;
        turns += (1ULL << std::popcount(ready)) - 1;
        for (unsigned move = ready; move; move = (move - 1) & ready) {
            const unsigned q = p | move;
            options |= 1u << value[q];
            a |= 1u - win0[q];
            b |= 1u - win1[q];
        }
        // With one coin, a player can also take the coin alone.
        b |= 1u - a;
        win0[p] = static_cast<std::uint8_t>(a);
        win1[p] = static_cast<std::uint8_t>(b);
        value[p] = static_cast<std::uint8_t>(std::countr_one(options));
        if (a != unsigned(value[p] != 0) || b != unsigned(value[p] != 1))
            throw std::logic_error("outcome mismatch");
    }
    unsigned winners = 1u - win0[0], only = 0;
    for (unsigned play = 1; play <= cards; play++)
        if (!win1[play]) {
            ++winners;
            only = play;
        }
    std::cout << t << ' ' << j << ' ' << unsigned(value[0]) << ' ' << winners << ' ' << only << ' '
              << states << ' ' << turns << '\n';
}
} // namespace
int main() {
    solve(-1, -1);
    for (int t = 0; t < int(n); t++)
        for (int j = 0; j < int(n); j++)
            if (t != j && j + 1 != t) solve(t, j);
}
