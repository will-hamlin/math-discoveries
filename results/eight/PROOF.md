# The largest ratio of output period to rule period

Let $z,w$ be positive integers and put $m=z+w$. On turn $t$ forbid offsets $B_t\subset\{-z+1,\ldots,w-1\}$, where $B_{t+p}=B_t$. Given any seed of $L$ distinct nonnegative integers, form $G$ thereafter by taking the least nonnegative $y$ unused so far with $y-t\notin B_t$. Define

$$
K(z,w)=\max\left(\{m\}\cup\left\{
\operatorname{lcm}(S): S\subset\mathbb Z_{>0},
\quad |S|\le\min(z,w),\quad \sum_{d\in S}d<m
\right\}\right)
$$

with empty lcm one. A positive $D$ is an additive period from $b$ if $G(t+D)=G(t)+D$ for all $t\ge b$.

**Upper bound.** There is an additive period $kp$ with $1\le k\le K(z,w)$. Writing $B=1+\max(\{0\}\cup\{G(i):i<L\})$, one may take $b\le L+B+z+m^5p$.

**Attainment.** For every $z,w$ there is a rule using both extremal offsets and a seed for which $p$ is the least rule period and $K(z,w)p$ is the least eventual additive period. The rule period may vary in this optimization.

The [Lean proof](lean/Optimal.lean) includes both directions. Askgaard's reversible column idea is central to the upper bound. We give the needed permutation argument below, along with a finite test for when it begins. See [sources and distinctions](STATUS.md).

## 1. Turn the sequence into a moving set

Set $T=L+B+z$. Just before any $t\ge T$, every $y<t-z$ has been used and every earlier output is below $t+w$.

For the first assertion, suppose $y$ is still missing and $y+z<t$. Then $G(t-1)<y$, since $y$ was legal on that turn. Repeat with $G(t-1)$ as the missing value just before turn $t-1$. Continuing backwards shows that all $t-L$ post-seed outputs before $t$ are below $y$. Thus $y\ge t-L\ge B$, so all seed values are below $y$ as well. This is impossible for $t$ distinct values.

For the second assertion let $y$ be the largest unused value below $t+w$. It exists by counting. By the first assertion $y\ge t-z\ge B$. All $t+w-y-1$ intermediate values $y+1,\ldots,t+w-1$ have appeared. Any earlier value greater than $y$ must have appeared at a post-seed turn $i$ with $i>y-w$, since $y$ had to be forbidden. At most $t+w-y-1$ turns are available, so there is no room for a value at or above $t+w$.

Now use the $m$ slots numbered $0,\ldots,m-1$. Slot $i$ represents $t-z+i$. Let $H_t$ contain the slots already used, and let $a_t=G(t)-(t-z)$. Then $|H_t|=z$ and $0\le a_t\le m$. Slot $m$ is an empty sentinel. The update is

$$
H_{t+1}=\{i-1:i\in H_t\cup\{a_t\},\ i>0\}.
$$

The pick $a_t$ is vacant and $0\in H_t$ exactly when $a_t>0$. For two times in the same phase (equal modulo $p$),

$$
a_t<a_u\quad\Longrightarrow\quad a_t\in H_u. \tag{1}
$$

Indeed $a_t$ was allowed in that phase and would otherwise have been chosen ahead of $a_u$. The proofs of [initialization](lean/Seed.lean) and [the window identity](lean/Window.lean) also permit a seed in arbitrary order.

## 2. A test that certifies a whole periodic tail

The following argument applies to **any** infinite stream satisfying the displayed update, (1), vacancy, the condition at zero and the slot bounds. Reset the time origin to the first such step.

For equal phases set $J(t,u)=|H_t\cap H_u|$. Inserting the two picks creates at least one new common element, the smaller pick by (1), or the common pick if equal. Both enlarged sets contain zero. Deleting zero and shifting therefore gives $J(t+1,u+1)\ge J(t,u)$. If $a_t<a_u$ and $a_u\in H_t$, both picks have become common and the increase is strict. Call an interval **clean** if for every pair of equal phases in it

$$
a_t<a_u\quad\Longrightarrow\quad a_u\notin H_t. \tag{2}
$$

Put $W=m^2$. The integer $\Phi(t)=\sum_{j=0}^{W-1}J(t,t+jp)$ never decreases and is at most $Wm$. Among the $Wm+1$ consecutive blocks of length $Wp$ starting at zero, some block has equal scores at its endpoints. Its starting time is at most $W^2mp=m^5p$. Every summand is constant over the block, so all times in the half-open block satisfy (2). See [Queue](lean/Queue.lean) and [Plateau](lean/Plateau.lean).

**A fixed permutation on a clean interval.** At one phase mark zero, $m$, and all picks made at that phase in the interval. Before each pick the occupied marks are exactly those strictly below it, by (1), (2), vacancy and the condition at zero. After insertion the occupied marks include the pick as well. The output slot $i-1$ for $1\le i\le m$ reads old slot $i$ if unmarked, and the preceding marked slot if marked. This is a permutation of the $m$ actual slots, fixed for that phase. Composing the $p$ permutations gives a single slot permutation for whole blocks. See [Routing](lean/Routing.lean).

**One more step.** Suppose the interval ending just before $t$ is clean and contains at least $W$ whole periods. Compare the states at $t-Wp,t-(W-1)p,\ldots,t$. Each transition between these samples uses the same permutation. A specified pair of slot indices returns within $m^2$ iterations because there are only $m^2$ ordered pairs. Thus any two bits of $H_t$ have occurred together in an earlier sample. Sentinel bits outside the window are identically zero.

Write $k=a_t$. We check both directions of (2) against all preceding samples of this phase.

* If an earlier pick $v>k$ is occupied now, repeat the bits at $k,v$. The matching sample picked at most $k$ because $k$ was allowed and vacant. It had $v$ occupied, contradicting (2).
* The pick $k$ itself has occurred earlier. For $k=0$ repeat its vacant bit. Otherwise take the largest earlier pick below $k$, or zero if none, and call it $y$. Its bit is one now. Repeat the one at $y$ and zero at $k$ together. The matching sample picked more than $y$ by the marked-prefix property, and at most $k$ by vacancy at $k$. No earlier pick lies strictly between them. Thus it picked $k$. Every earlier sample with a smaller pick therefore had $k$ vacant by (2).

The clean interval extends forever by induction. In particular, from its beginning, each full period applies the same permutation $\sigma$ to the state. After $\operatorname{ord}(\sigma)$ periods the state returns, and (1) and vacancy force identical picks thereafter. This proves the independent bound $p\cdot g(m)$, where $g(m)$ is the maximum order of a permutation of $m$ objects. See [Pairs](lean/Pairs.lean) and [Forever](lean/Forever.lean).

## 3. Why the sharp formula has two terms

If the picks on this tail are always zero or $m$, the update simply rotates the state by one slot. After $mp$ steps both state and phase return. This is the first term in $K$.

Otherwise start sampling at an interior pick $0<x<m$, once every $p$ turns. Each slot gives a repeating binary word, its **profile**. A shift of the word by one sample is the word of another slot because of the block permutation. Put in $S$ every distinct least period $d>1$ of these words. Each such word has $d$ distinct shifts, all occupying slots of period $d$. They include a one and a zero at sample zero. Therefore

$$
|S|\le\min(z,w),\qquad \sum_{d\in S}d\le m.
$$

After $\operatorname{lcm}(S)$ blocks all slots return. If the sum is strictly smaller than $m$, we are done.

Suppose the sum is $m$. Then all slots vary, and for each period there is exactly one family of cyclic shifts. At the chosen phase the profile at $x$ is contained in the profile at zero, as sets of sample times when the bit is one. The containment is strict at the first sample. Indeed, an occupied $x$ implies a pick greater than $x$ by (2), while the first pick is $x$ itself. The two words cannot be shifts of one another, since shifts contain equally many ones per period. Thus their periods $d,e$ are different. Nor can they be coprime. The Chinese remainder theorem would then put a one of the smaller set at a zero of the larger set.

Choose a shared prime and divide the length with the smaller exponent of that prime by it, choosing either in a tie. The lcm stays unchanged. Remove any duplicate or unit lengths. This frees a slot without increasing the number of lengths, proving the upper bound. Any period obtained later in an already periodic tail holds from its beginning, by shifting forward by sufficiently many copies of the first period. See [Profiles](lean/Profiles.lean), [Packing](lean/Packing.lean), [Strict](lean/Strict.lean) and [Upper](lean/Upper.lean).

## 4. Building examples that attain the maximum

The term $m$ is attained with no seed by always forbidding every interior offset. Each block of $m$ numbers rotates by $w$, with offsets $w$ for $z$ turns and $-z$ for $w$ turns. Both runs are nonempty. This is [Askgaard's Example 1](https://math.colgate.edu/~integers/vg3/vg3.pdf#page=2), formalized in [Rotation](lean/Rotation.lean).

For the other term take any nonempty set $S$ of distinct lengths at least two allowed by the formula. Suppose first $z\le w$. Set $p=m-1$. In $p$ consecutive phases, reserve a contiguous group of $d$ phases for each $d\in S$. Let $\pi$ rotate each group forward by one place and fix unused phases. Put $z$ marks in the first block so every group contains both marks and blanks. This is possible because

$$
|S|\le z\le p-|S|.
$$

For the right inequality use $2|S|\le p$ and $z\le w$. In a group with $h$ marks, mark its last place and its first $h-1$ places. Fill any remaining marks in the unused phases. Move all marks by $\pi$ at each new block.

Use the $z$ marked positions in block zero as seed values. On turn $z+kp+i$ with $0\le i<p$ the ordinary output is $kp+i$. Block all interior offsets except the offset that gives the alternative output

$$
(k+1)p+\pi(i).
$$

The distance from the ordinary to the alternative output is $p+\pi(i)-i$, between one and $p+1=m$. A distance of $m$ needs no exemption. The first phase has distance at least $p\ge2$, and a group's last phase has distance strictly less than $p$. Hence both ends of the forbidden band are used.

At the start of each block the positions already taken in it are exactly its marks. All earlier positions have been taken. An unmarked phase writes its ordinary output. A marked phase sends its answer into the next block. The destination is unused because $\pi$ is a permutation. This proves by induction that the sequence follows the greedy rule.

The last place of a $d$-group is the only phase with alternative distance $p+1-d$. It uses that distance and then, one block later, uses the ordinary output exactly when $k\equiv0\bmod d$. This follows by rotating the chosen consecutive group of marks. Thus any eventual output period must preserve that phase and that change. It is divisible by $pd$ for every $d\in S$. See [Tracks](lean/Tracks.lean), [Schedule](lean/Schedule.lean), [Rules](lean/Rules.lean) and [Markers](lean/Markers.lean).

If $z>w$, start with the reversed parameters and invert the resulting permutation $G$. It is onto by the first assertion of §1. Transpose the exclusion relation, so $d$ is forbidden at $n$ exactly when $-d$ was forbidden at phase $(n+d)\bmod p$. The extrema exchange roles. After a finite prefix the inverse $H$ is greedy. Indeed for $y<H(n)$ unused by $H$, one has $G(y)>n$. Since $G(H(n))=n$, the value $n$ was available on turn $y$ except for an exclusion. Take the prefix long enough that $n$ exceeds all original seed values, so $y$ was outside the original seed. This proves the required transposed exclusion. Every additive period of the inverse transfers to the original tail. See [Transpose](lean/Transpose.lean).

Finally choose the term attaining $K$. Every eventual output period is now a multiple of $Kp$, and the upper bound supplies one at most $Kp$. A smaller rule period would contradict the same upper bound. Thus both least periods have the claimed values. This is [`Mex.optimal`](lean/Optimal.lean).
