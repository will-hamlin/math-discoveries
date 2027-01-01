# The girth-seven conjecture for well-ve-covered graphs

**Theorem.** Every finite nonempty well-ve-covered graph of minimum degree at least three has a cycle of length at most six.

This gives another proof of [Büyükçolak and Kuenzel, Conjecture 5.6](https://arxiv.org/pdf/2612.08962v1#page=20), [previously proved elsewhere](STATUS.md). If the girth were at least seven, a suitably chosen independent isolating set would be an efficient dominating set. [Quintero, Theorem 1.3](https://doi.org/10.5281/zenodo.25372806) excludes that possibility. Neither step requires connectivity.

We also reprove a [stronger structural statement](#6-the-stronger-conclusion-without-a-degree-bound) in which the only connected exception to efficient domination is the seven-cycle.

All graphs are simple. A set is **isolating** when the vertices outside its closed neighborhood are independent. Equivalently, every edge has a dominated endpoint. We assume every inclusion-minimal independent isolating set has size $m$ (the well-ve-covered condition), the minimum degree is at least three and the girth is at least seven.

## 1. Private neighbors and exchanges

A maximal independent set dominates the graph, so such minimal sets exist. Choose an independent isolating set $D$ of size $m$ maximizing $|N[D]|$. Call any such choice optimal. Write $Z=V\setminus N[D]$. Every independent isolating set has size at least $m$, and one of size $m$ is automatically minimal. In an independent isolating set, a member $d$ is indispensable exactly when it has a **private neighbor**, a vertex with $d$ as its only neighbor in the set. Indeed, removing $d$ uncovers an edge to such a vertex. If none exists the only new undominated vertex is $d$, which has no neighbor among vertices that were already undominated.

For $d\in D$ let $E_d$ be its private neighbors. Call a private neighbor active if it has a neighbor in $Z$. Call $d$ a singleton if $|E_d|=1$. A vertex outside $D$ adjacent to at least two members of $D$ is shared.

**Flip.** If $E_f=\{t\}$, replace $f$ by $t$. Independence holds and every previously dominated vertex is still dominated. Optimality forces the same $Z$, so $t$ is inactive. In the new set $t$ is itself a singleton with private neighbor $f$, since no other neighbor of $t$ was adjacent to $f$. If $t$ touches some $q\in E_d$ for $d\ne f$, then this flip changes $E_d$ precisely by deleting $q$. The path $d,q,t,f$ prevents $d,f$ from sharing any neighbor, by the exclusion of shorter cycles. No other neighbor of $d$ touches $t$.

**Shared vertex.** If $x$ is shared, some center in $U=N(x)\cap D$ has an active private neighbor. Otherwise replace $U$ by $x$. The members of $U$ are now dominated, and no two have any other common neighbor. All newly undominated vertices belong to the private sets of $U$, which together are independent by the exclusion of triangles and five-cycles. None touches $Z$. This smaller independent isolating set is impossible.

**Two private neighbors.** If $|E_d|=2$, both cannot be active. More generally, if at least two private neighbors of $d$ are active, replacing $d$ by **all** of them gives an independent isolating set. Only inactive private neighbors can lose domination. Each added vertex has a private neighbor in $Z$, since two neighbors of $d$ cannot share another neighbor. The new set is too large to be minimal. Some other center $f$ must have lost every private neighbor. There is at most one edge between $E_d$ and $E_f$, by the girth assumption, so $f$ was a singleton touching one of the added vertices through its private neighbor. If $|E_d|=2$ and both were active, the flip at $f$ would leave $d$ with a single active private neighbor, which the flip observation forbids.

Call a center a **pair center** if it has two private neighbors, one active. That active neighbor touches exactly one $z\in Z$. Indeed, replacing the center by its active private neighbor preserves isolation, loses at most the one inactive private neighbor from the dominated set, and gains all the active neighbor's neighbors in $Z$. We say the center lies over $z$.

**Exchange.** Suppose $d$ has exactly one active private neighbor $p$. Choose $z\in N(p)\cap Z$ and an inactive $q\in E_d$. Replace $d$ by $z,q$. They are nonadjacent by girth. The set is independent and isolating, and $p,d$ are respectively private neighbors of $z,q$. Only inactive private neighbors of $d$ can lose domination. Some old center must lose all private neighbors. Therefore one of the following holds.

* A singleton's private neighbor touches $q$.
* A pair center over $z$ has its inactive private neighbor adjacent to $q$.

Indeed, a singleton's only private neighbor cannot touch $z$. Each of $q,z$ can touch at most one private neighbor of a given center. If two private neighbors are lost, the one touching $z$ is active and the other must be inactive by the preceding observation.

## 2. A seven-cycle that can be rotated

A pair center $v$ over $z$ must have a partner $w$ over $z$ with the two inactive private neighbors adjacent. The first alternative of the exchange is impossible since a flip would leave $v$ with a single active private neighbor.

There are exactly two pair centers over $z$ whenever there is one. All the active neighbors in question are distinct and adjacent to $z$. For any chosen centers over $z$, remove them, add $z$, and add a maximal independent set on their inactive private neighbors. This preserves isolation. The private neighbors are covered, and a shared neighbor of two removed centers would give a cycle of length at most six via $z$. The removed centers can therefore be left undominated alongside the old undominated vertices other than $z$. If the graph of inactive neighbors has a vertex of degree at least two, take three centers and the middle inactive neighbor. If it has two disjoint edges, take those four centers and at most two inactive neighbors. Both exchanges reduce size. Since there are no isolated vertices in that graph, exactly one edge remains.

In cyclic order the seven vertices are

$$
z,\ p,\ v,\ q,\ s,\ w,\ r ,
$$

where $E_v=\{p,q\}$ and $E_w=\{r,s\}$. This cycle $C$ has no chord. Every outside neighbor of $C$ is dominated by $D\setminus\{v,w\}$ and none belongs to $D$. This follows at $v,w$ from the exact private sets, at $p,r$ from the uniqueness of their neighbor in $Z$, at $q,s$ from inactivity and at $z$ from independence of $Z$. An outside vertex cannot touch two vertices of $C$.

We can therefore replace $v,w$ by any two vertices of $C$ at distance three along it. The result is again optimal. Exactly one cycle vertex is undominated, and we can prescribe it by taking the centers two steps on either side of that vertex. They are again pair centers. Each has just its two cycle neighbors private, exactly one of which touches the new undominated vertex. In particular replacing $v$ alone by $p$ makes $q$ the undominated vertex.

## 3. Two shared neighbors

Call $x$ a **link** between $f$ and $v$ when $N(x)\cap D=\{f,v\}$ with $f\ne v$.

Suppose a singleton $f$ with private neighbor $t$ is linked to a pair center $v$ by $x$. We use the notation of Section 2, with cycle $C$ in order $z,p,v,q,s,w,r$. We will rule out this configuration. For clarity, after any rotation only the two named centers of $C$ change. Put $Z_0=Z\setminus\{z\}$.

**The opposite link.** There is also a link $y$ between $f$ and $w$, and $t$ has no neighbor on the cycle.

Indeed, $f,x,t$ are outside $C$ by the description of its boundary. Rotate to leave $v$ undominated, choosing $z,s$. The vertex $t$ stays private and inactive. It cannot touch any cycle vertex within two cycle steps of $v$, since the path $t,f,x,v$ would close a cycle of length at most six. In particular it misses $z,s,v$. The link $x$ becomes active and private for $f$. Any other gain requires a link to $w$, since $f$ and $v$ cannot have a second common neighbor. If there were no gain besides $x$, then $f$ would be a third pair center over $v$, alongside $z,s$. Thus $y$ exists and is unique. It is outside $C$ and distinct from $x$. The path $t,f,y,w$ now excludes all remaining contacts of $t$ with $C$.

The argument also shows exactly what changes for $f$. With $v$ left undominated its private neighbors are $t,x,y$. With just $v$ replaced by $p$ they are $t,x$. In the latter case $x$ can have at most one neighbor in $Z_0$ by the two-private-neighbor observation. The same bound holds for $y$ by reflection. This bound applies to **every** link between a singleton and a pair center in **any** optimal set, since a link cannot touch the cycle anywhere else.

**Neither link touches $Z_0$.** Suppose $x$ has a neighbor there. Rotate to leave $v$ undominated. Now $x$ touches at least two undominated vertices. If $y$ is inactive, apply the exchange to $f$ using $v,t$. The pair centers over $v$ are $z,s$, with inactive private neighbors on $C$, which $t$ misses. Thus a singleton can flip to delete $t$ from $E_f$. This would leave just $x,y$, impossible because $x$ has two undominated neighbors.

If $y$ is active, the observation about two active neighbors gives a singleton whose flip deletes $x$ or $y$ from $E_f$. Deleting $y$ would leave $E_f=\{t,x\}$ with $x$ touching two undominated vertices. So $x$ is deleted. Now $f$ is a pair center with private neighbors $t,y$. The new singleton and $f$ are linked by $x$, which still touches at least two undominated vertices because a singleton flip preserves the undominated set. This violates the preceding bound. By reflection $y$ cannot touch $Z_0$ either.

## 4. Two rotations give a short cycle

Rotate again to leave $v$ undominated. Only $x$ is active among $t,x,y$. As above, the exchange using $v,t$ forces a singleton $g$ with private neighbor $u$ adjacent to $t$. This is a center other than $f,z,s$. The vertex $u$ is outside $C$ and has no neighbor on it. Indeed, it cannot touch $z$, a center. The paths $u,t,f,x,v$ and $u,t,f,y,w$ exclude contacts within one cycle step of $v$ or $w$, covering the rest. Here $u$ differs from $x,y$ by privacy.

Flip $g$ to $u$. Then $f$ is a pair center over $v$ with private neighbors $x,y$. The centers $z,s$ retain both their private cycle neighbors because $u$ misses $C$. At least one must gain another private neighbor, or there would be three pair centers over $v$. Such a gain requires a link to $g$ just before its flip. The opposite-link result of Section 3, applied **before** the flip to $g$ and the pair $z,s$, gives both links. Call them $X$ at $z$ and $Y$ at $s$.

We now evaluate these same vertices in a single fixed set

$$
D^*=(D\setminus\{f\})\cup\{t\}.
$$

Start from the rotation with centers $z,s$ **before** flipping $g$. Returning to $D$ restores $v,w$ and gives $g$ the private neighbors $u,X,Y$ exactly, by Section 3. Indeed $X,Y$ each touch $C$ just once, and $u$ misses it. Flipping $f$ to $t$ deletes just $u$ by the flip observation. Thus in $D^*$ the private neighbors of $g$ are exactly $X,Y$. Since $X$ touches the undominated vertex $z$, the center $g$ is a pair center over $z$ with inactive private neighbor $Y$ adjacent to $s$.

Repeat the argument with $v,w$ interchanged. This time the rotation uses $z,q$, and in the **same** set $D^*$ it produces a pair center over $z$ with inactive private neighbor $Y'$ adjacent to $q$. The vertices $Y,Y'$ are distinct since an outside vertex cannot touch both $s$ and $q$. The centers are therefore distinct. Their inactive neighbors must be adjacent by Section 2, giving the four-cycle $Y,s,q,Y'$. This contradiction rules out any link between a singleton and a pair center.

## 5. From arbitrary degrees to efficient domination

**Every center with an active private neighbor is a pair center.** Otherwise take a counterexample $d$ minimizing $|E_d|$ over all optimal sets. We have $|E_d|\ge3$. If at least two private neighbors are active, a singleton flip deletes one and leaves another active.

If exactly one is active, choose an undominated neighbor $z$ of it. Apply the exchange with that same $z$ to each of two inactive private neighbors. Unless a singleton flip is available, both must touch inactive private neighbors of pair centers over $z$. They cannot touch the same one by the exclusion of four-cycles. Touching different ones gives a five-cycle, since those two are adjacent by Section 2.

In either case flip the indicated singleton. Now $d$ has a smaller private set with an active member, so by minimality it is a pair center. The deleted private neighbor links $d$ to the new singleton, contradicting Section 4.

**Every undominated vertex has degree at most two.** Fix an undominated vertex $z$. If a neighbor $b$ is shared, it touches a pair center $h$ by Section 1 and the preceding paragraph. Replace $h$ by its active private neighbor $a$ as in Section 2. The path $a,h,b,z$ and the girth bound ensure that $a$ misses $z$ and every neighbor of $z$. Thus $z$ stays undominated and the number of centers at distance two from it strictly decreases. Repeat until all neighbors of $z$ are private. Each is now active, hence belongs to a pair center over $z$. They belong to distinct centers by the exclusion of four-cycles. Section 2 therefore gives degree at most two.

Under the minimum-degree assumption this proves $D$ dominates the graph. The shared-vertex observation forbids any shared vertex, so each vertex belongs to exactly one closed neighborhood of a member of $D$. This gives the efficient dominating set excluded by Quintero's theorem and completes the proof.

## 6. The stronger conclusion without a degree bound

In a finite connected well-ve-covered graph with at least two vertices and girth at least seven, either there is an efficient dominating set or the graph is the seven-cycle.

Indeed, the proof through the degree bound on an undominated vertex used no degree assumption. If there is an undominated vertex $z$, it has a neighbor. Apply the preceding reduction to make that neighbor private, obtaining a pair center over $z$. The resulting seven-cycle can be rotated to make **each** of its vertices undominated in some optimal set. They all have degree at most two, and their two cycle edges exhaust that degree. Connectivity leaves no vertex outside the cycle. If there is no undominated vertex, use the shared-vertex observation as before.

The exception is real. On $C_7$ a single vertex cannot isolate. Two independent vertices isolate exactly at cycle distance three, and any independent triple contains such a pair. Thus all minimal independent isolating sets have size two. An efficient dominating set would partition seven vertices into triples.
