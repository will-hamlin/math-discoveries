# A finite test for the order of starts

This experiment is separate from the period theorem. The question in [Brouwer, Horváth, Molnár-Sáska and Szabó, §8.6](https://research.tue.nl/files/1993931/624288.pdf#page=8) asks whether starts $f(x,s)=x$ and $f(y,r)=y$ with $s>r$ always have $x>y$. We have no proof of that assertion. The following stronger test looks for an obstruction before either start is known.

## Test

Before processing row $r$, call a label $x>r$ unresolved if no earlier row index $b<r$ has $D(b)=x$ or $f(x,b)=x$. Put

$$
H_r(x)=\#\{t:r\le t<x,\ f(t,b)\ne x\text{ for all }b<r\}.
$$

These are the columns between $r$ and $x-1$ still available for a copy of $x$. Test whether $H_r$ is nondecreasing on the unresolved labels. Ties are allowed.

**Why a proof of the test would suffice.** Suppose $x<y$ start in rows $s>r$, respectively. Both are unresolved before row $r$ by the opening theorem. Propagation from the start of $y$ gives $H_r(y)=0$. On the other hand $f(x,r)>x$, since a value at most $x$ would freeze row $r$ before its start at $y$. By [coverage](../../chomp-growth/lean/Game.lean), the smaller candidate $x$ is in the earlier row history or the earlier portion of column $x$. Column $x$ is impossible because $f(x,s)=x$. The diagonal is impossible because $x$ is a start. So $f(t,r)=x$ at some $r<t<x$. This column cannot have $x$ in an earlier row, giving $H_r(x)>0$. The hypothetical inversion would therefore violate the test.

**Update.** Initially $H_0(x)=x$. For a label that remains unresolved after row $r$, remove one if $D(r)<x$, and one more if $f(t,r)=x$ for some $r<t<x$. The first term removes column $r$. If $D(r)<x$, the diagonal maximum precludes a copy there. If $D(r)>x$, coverage places a copy in that column because earlier diagonals are ruled out. Equality resolves the label. The second term removes the newly occupied column, which is unique by row distinctness. Frozen values below the current column cannot contribute.

## Evidence

[The run through label 100,001](scan-100001.txt) classified all labels, including 41,421 starts. It compared **3,180,260,819 adjacent pairs** of unresolved labels across the successive rows, with 1,431,585 ties and zero inversions. These comparisons are dependent, and many labels are compared repeatedly. This is finite evidence for the test. The 2005 authors already studied the order of the actual starts numerically on a similar scale.

The scanner discards answers above the chosen bound $B$. A discarded value cannot exclude any candidate at most $B$. In a row not yet frozen, the mex is at least the current column, so contributions from earlier frozen values below that column can also be skipped. The `d` field clips larger diagonal entries to $B+1$. The auxiliary `drops` field counts decreases of this clipped sequence only. The last optional argument prints the claim for every label, positive for a diagonal and negative for a start, with absolute value equal to one plus the row index.

## A second scan

For each start of width $p$ the [extra check](order.h) stores the larger labels used by its row before it froze. It then processes all the starts in order of width. A bit for each row already deleted lets it count the surviving indices before the actual row and test the [deletion rule](../STARTS.md). Intersecting the history of the larger label with the complement of the smaller label's history, restricted to rows frozen strictly before the smaller width, counts the skips. The [scan through 32,768](scan-32768.txt) found only zero or one skip per consecutive pair. The Lean proof concerns the implication from a reversal to at least two skips. No finite test is assumed by that proof.

## Reproduce

Run from this directory with a 64-bit GCC or Clang and Python 3.10 or later. The full scan needs approximately 1.25 GB of memory.

```sh
cc -std=c11 -O3 -march=native rankscan.c -o rankscan
python -B compare.py ./rankscan
./rankscan 100001
cc -std=c11 -O3 -march=native -DCHECK_ORDER rankscan.c -o rank-order
python -B compare.py ./rank-order
./rank-order 32768
```

For the Windows Lean compiler use `leanc -O3 -march=native -DLEAN_STANDALONE rankscan.c -o rankscan.exe`. Add `-DCHECK_ORDER` to include the second scan, which uses two bit matrices and about 270 MB at 32,768. The [comparison](compare.py) uses literal sets of occupied columns encoded as Python integers. It checks seven bounds including word boundaries and every label through 1,850 against the [C implementation](rankscan.c). The recorded long run used the same scan before minor portability and counter-width changes. The smaller tests were repeated after those changes. Neither this experiment nor its output is used as a lemma by the Lean proofs.
