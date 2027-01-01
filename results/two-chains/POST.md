# A puzzle about repeating patterns

## First post

I give you the code for a game. You can calculate any term of its losing-position pattern. I even tell you the shortest eventual period is exactly four.

Can you write a program that always tells you how far to look before the pattern is guaranteed to repeat forever?

An overestimate is fine. It can be as large as you like.

## Reveal

No. Here are two patterns the games can produce.

```text
+3 +1 −1 −3 | +3 +1 −1 −3 | +3 +1 −1 −3 | …
+3 +1 −1 −3 | +3 +1 −1 −3 | +3 +3 −1 −1 | …
```

In the second line the switch can happen after any number of blocks. Block zero starts the sequence. For block $s$, run a given program for $s$ stages and use the second pattern if it has finished. If it never finishes, the first line continues forever.

A guaranteed bound would tell you when to stop waiting. That would solve the halting problem.

## Where the numbers come from

Start with three piles of sizes $3,m,n$. Remove any positive number from one pile per turn. Last move wins. The code may enforce one extra rule. If pile three has at most $M$ counters, pile two is automatically trimmed to at most $M$ as well.

At each $m$, exactly one $n$ makes the player to move lose. The numbers above are $n-m$. The code can answer every comparison by a finite simulation without ever having to decide whether the switch will happen.

[Proof and Lean files](https://github.com/will-hamlin/math-discoveries/tree/main/results/two-chains) · [The 2003 question about finite descriptions](https://math.colgate.edu/~integers/dg3/dg3.pdf#page=13)
