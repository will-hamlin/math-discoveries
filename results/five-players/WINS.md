# All five-player wins for the pair

Read each cell as the complete set of starting numbers for which the named pair can force the last move. Ranges include both endpoints. At every other start of at least two ones, the other three players can force the last move.

| Seats | Fibonacci | Tribonacci | Four-term |
| --- | --- | --- | --- |
| 1 and 2 | 2–4 | 2–5, 11–12 | 2–5, 12–13 |
| 1 and 3 | 2 | 2–3, 6 | 2–3, 6–7 |
| 1 and 4 | 2 | 2–3 | 2–3 |
| 1 and 5 | 2, 7 | 2–3, 9–10 | 2–3, 10–11 |
| 2 and 3 | 3–4 | 4–6, 11–12 | 4–7, 12–13 |
| 2 and 4 | 3–6, 8 | 4–5, 7–8 | 4–5, 8–9, 14 |
| 2 and 5 | 3–4 | 4–5 | 4–5 |
| 3 and 4 | 5–6, 10 | 6–8, 13–14, 19–21, 26–27 | 6–9, 15–16, 21–24, 29–38, 44–45, 50–53, 58–61 |
| 3 and 5 | Never | 6 | 6–7 |
| 4 and 5 | 5–6, 10 | 7–8, 13–14, 19–21, 26–27 | 8–9, 15–16, 21–24, 29–38, 44–45, 50–53, 58–61 |

The seat numbers are fixed. Player 1 moves first. Rotating the seats without changing the first mover can change the answer.

For instance, with 61 ones in the four-term game, players 3 and 4 can win. With 62 ones they lose. In fact the same pair loses at 54 through 57 and wins again at 58 through 61. A loss at one starting number does not imply a loss for all larger starts.

## Reproduction

The [data file](certificates.json) gives every start individually in `wins`. The [first checker](verify.py) evaluates the game with absolute seats. The [second checker](independent.py) rotates the seats after every move and searches for complementary wins. Together with the [unbounded proof](PROOF.md#from-a-finite-set-of-boards-to-every-larger-start), these finite computations settle every entry.

[Overview](README.md) · [Proof](PROOF.md) · [Sources](STATUS.md)
