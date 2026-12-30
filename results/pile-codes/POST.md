# One coin, nine ways

## Post

12 piles. Nine have one counter each. The others have 10, 20 and 40. A bank holds 7 coins.

Take one counter from each of any piles you choose, or take any positive number of bank coins. Last move wins.

Only one move wins. Which one? What if the bank has 8 coins?

## Answer

With 7 coins, take all nine singles and one from the pile of 10.

With 8, leave any one single. Take the other eight and one each from 10 and 40.

That extra coin turns one winning move into nine.

## The surprise

At 16 coins, leave two singles. There are 36 pairs. At 24, leave three. There are 84 triples.

The counts go 1, 9, 36, 84, 126, 126, 84, 36, 9, 1. It’s a row of Pascal’s triangle hiding in the game.

## The trick

Below 79 coins, divide the bank by 8 and drop the remainder. That tells you how many singles to leave. For every choice of those singles, exactly one way to play the big piles wins. At 79, go second. Above it, take the bank down to 79.

## Build your own

Start with any number of singletons. Each new pile gets one more counter than all the earlier piles combined. Every extra pile doubles the width of each block of answers. Lean checked the proof for every size.

## Image descriptions

* **Puzzle.** Nine individual green counters A through I, three blue stacks labeled 10, 20 and 40, and seven gold bank coins. You may take one from each pile in a nonempty selection or take any positive number of coins. Last move wins. Which first move wins? How many win with eight coins?
* **Answer.** The seven-coin solution marks all nine singles and pile 10. The eight-coin example marks all but E, plus 10 and 40. Any one of the nine singles can play the role of E.
* **Pattern.** The counts by bank size are 1 for 0–7, 9 for 8–15, 36 for 16–23, 84 for 24–31, 126 for 32–39 and 40–47, 84 for 48–55, 36 for 56–63, 9 for 64–71 and 1 for 72–78. The count is zero at 79 and one above 79.
* **Proof.** Leaving a single gives score 1. The two decisions on pile 10 give scores 2 and 3. Pile 20 expands them to 4 through 7, then pile 40 to 8 through 15. A winning move leaves the same score as the bank.
* **General rule.** Five single counters beside piles of 6, 12 and 24. Each bank from 16 to 23 requires leaving a pair of singles. All ten pairs give a different winning move.

## Credit and scope

Will Hamlin with OpenAI Codex. This is slow Moore Nim with all piles eligible, alongside an independent Nim pile. [Gurvich, Heubach, Ho and Chikin](https://math.colgate.edu/~integers/ug3/ug3.pdf#page=7) give the earlier all-even losing test. The counting question is our formulation. No publication priority is claimed.
