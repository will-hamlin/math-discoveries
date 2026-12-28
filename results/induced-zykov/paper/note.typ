#let ink = rgb("#173145")
#let teal = rgb("#006D65")
#let gray = rgb("#506777")
#let rule = rgb("#B9C9CF")
#let regular = "Libertinus Serif"
#let sans = "Bitstream Vera Sans"
#let repo = "https://github.com/will-hamlin/math-discoveries"
#let original = "https://arxiv.org/pdf/2410.19959v1#page=28"
#let entry = repo + "/tree/main/results/induced-zykov"
#let formal = repo + "/blob/main/formal/Zykov/Question.lean"
#let lab(body, color: teal, size: 8pt) = text(
  font: sans, size: size, fill: color, weight: "bold", tracking: 0.45pt, body,
)
#let hair() = line(length: 100%, stroke: 0.55pt + rule)
#let web(url, body) = link(url, text(fill: teal, body))
#set document(title: "Prescribing a balanced union of cliques in a regular graph",
  author: "Will Hamlin", description: "An answer to Question 6.3 of Galvin and Marmorino")
#set page(paper: "us-letter", margin: (x: 61pt, top: 64pt, bottom: 61pt),
  header-ascent: 14pt, footer-descent: 14pt,
  header: [
    #grid(columns: (1fr, auto), lab[GRAPH THEORY   /   02], lab(
      color: gray, [MATH DISCOVERIES],
    ))
    #v(1.5pt)
    #hair()
  ],
  footer: [
    #hair()
    #v(1.8pt)
    #grid(columns: (1fr, auto),
      text(font: sans, fill: gray, size: 8pt)[#web(repo)[will-hamlin/math-discoveries]   /   Induced cliques],
      context lab(color: ink)[#counter(page).display("1 / 1", both: true)],
    )
  ],
)
#set text(font: regular, size: 11.4pt, fill: ink, lang: "en")
#set par(leading: 0.54em, spacing: 1.04em, justify: true)
#set math.equation(numbering: none)
#show math.equation.where(block: false): it => box(it)
#show math.equation.where(block: true): set block(above: 0.88em, below: 0.88em)
#show heading.where(level: 1): set text(size: 21pt, weight: "bold", fill: ink)
#show heading.where(level: 1): set block(above: 0pt, below: 1em)
#show heading.where(level: 2): set text(size: 14pt, weight: "bold", fill: teal)
#show heading.where(level: 2): set block(above: 1.25em, below: 0.68em)
#let section(id, title) = heading(level: 1)[#text(fill: teal)[#id]#h(9pt)#title]
#let cap(num, body) = block(above: 6pt, below: 8pt)[
  #set text(size: 10.1pt, fill: gray)
  #set par(leading: 0.45em, justify: false)
  #lab(size: 7.4pt)[FIG. #num]#h(5pt)#body
]
#let claim(name, body) = block(
  width: 100%, inset: (left: 13pt, y: 3.5pt), stroke: (left: 2pt + teal),
  above: 14pt, below: 14pt, breakable: false,
)[#text(weight: "bold", fill: teal)[#name.] #body]
#let eq(num, body) = block(above: 10pt, below: 10pt)[
  #grid(columns: (33pt, 1fr, 33pt), align: (center+horizon, center+horizon, right+horizon),
    [], body, text(size: 10.5pt, fill: gray)[(#num)],
  )
]
#let data(columns, ..cells) = align(center, table(
  columns: columns, align: center+horizon,
  stroke: none, inset: (x: 13pt, y: 5pt),
  table.hline(stroke: 0.8pt + teal), ..cells, table.hline(stroke: 0.5pt + rule),
))

#block(above: 0pt, below: 12pt)[
  #set par(leading: 7pt, justify: false)
  #text(size: 27pt, weight: "bold")[Prescribing a balanced union of cliques \
  in a regular graph]
]
#text(font: sans, size: 9pt, fill: gray)[*Will Hamlin*  #h(4pt) / #h(4pt) 28 December 2026 #h(4pt) / #h(4pt) With assistance from OpenAI Codex]
#v(8pt)

Given the order, degree and a bound on the independence number of a regular graph, how much of the graph can we prescribe? We answer #web(original)[Question 6.3 of Galvin and Marmorino] and characterize the triples for which a graph exists.

Write $Z(s,a)$ for the disjoint union of $a$ cliques with sizes differing by at most one and summing to $s$. Allow empty parts. All graphs are finite and simple. A triple of nonnegative integers $(n,d,a)$ is _feasible_ if some $d$-regular graph on $n$ vertices has independence number at most $a$.

#claim[Theorem 1][For every feasible triple there is such a graph $G$ with a set of $s$ vertices inducing $Z(s,a)$, where
$ s = min(floor(n/2), n-d). $
Take $s=0$ when $n=0$. If $1 <= a <= s$, this realization has $alpha(G)=a$.]

== A witness on 19 vertices

For $(n,d,a)=(19,6,4)$ we need $s=9$. Start with four disjoint cliques of sizes $5,5,4,5$. Reserve two vertices from each of the first three and three from the last. Only add edges that leave the graph on those nine vertices unchanged.

#image("witness.pdf", width: 100%, alt: "The top row induces three disjoint edges and a triangle. Each row of the full adjacency matrix has six entries.")
#cap[1][At left, each column is complete. At right, a square in row $i$ and column $j$ marks an edge $i j$ in the finished graph. Each row has six squares. The outlined block gives the induced graph. #web(repo + "/blob/main/results/induced-zykov/examples/19-6-4.json")[Vertex and edge lists].]

The four columns limit an independent set to four vertices. Choosing one reserved vertex from each column attains four. The 21 edges added between columns raise every degree to six. The central problem is to arrange the extra edges at every feasible degree.

*Scope.* We may choose a new realization. For example, at $(6,3,3)$ the triangular prism has independence number two. Switching to $K_(3,3)$ gives the requested three independent vertices.

#pagebreak()
#section[1][Which triples are feasible?]

For $d>0$, any independent set $I$ in a regular graph satisfies $d abs(I) <= d(n-abs(I))$ by counting edges leaving the set. If $I$ is nonempty, the $d$ neighbors of any member also lie outside it. Thus $abs(I) <= s$. When $a>s$ we can use the bound $s$ instead, as $Z(s,a)=Z(s,s)$. For $d=0$, feasibility forces $a >= n$ and any $s$ vertices work. When $n=0$, take the empty set.

#claim[Theorem 2][Suppose $1 <= d < n$ and $1 <= a <= s$. Feasibility is equivalent to the parity condition that $n d$ is even, the bound $n <= a(d+1)$ and the following two implications.
$ a=2, quad n " odd" & quad ==> quad 5(n-d-1) <= 2n, \
  a>=3, quad n=a(d+1)-1 & quad ==> quad d=2. $]

Evenness follows by summing degrees. The closed neighborhoods of a maximal independent set cover all vertices. Each neighborhood has size $d+1$, giving the second condition.

== The obstruction at odd order

A triangle-free $r$-regular graph of odd order $n$ satisfies $5r <= 2n$. Suppose instead that $5r>2n$. Whenever $u$ and $v$ have a common neighbor $w$, their neighborhoods both avoid $N(w)$. Thus
$ abs(N(u) inter N(v)) >= 2r - (n-r) = 3r-n > r/2. $

Fix $x$. Color a vertex red if its neighborhood meets $N(x)$ and blue otherwise. Each red vertex sees more than half of $N(x)$, so two red vertices share a neighbor and cannot be adjacent. Two adjacent blue vertices would have disjoint neighborhoods, both disjoint from $N(x)$, forcing $3r <= n$. Thus every edge crosses the color classes. Positive regular degree makes their sizes equal, contradicting odd order.

When $a=2$ and $n$ is odd, take the complement. It is triangle-free and regular of degree $r=n-d-1$, so the first implication follows.

== One vertex short of the covering bound

Suppose $a >= 3$ and $n=a(d+1)-1$. A maximum independent set must have $a$ members by the covering bound. Their closed neighborhoods cover one vertex twice and all others once.

Each of the $a-2$ neighborhoods outside that overlap is a clique. Otherwise two nonadjacent vertices in it could replace its center and enlarge the independent set, since neither sees another center. Each clique has size $d+1$, making it a component. Removing them leaves a $d$-regular graph on $2d+1$ vertices with independence number at most two.

Its complement is triangle-free and also $d$-regular, so $5d <= 2(2d+1)$. This gives $d <= 2$, and parity on the remaining odd order rules out $d=1$. This proves necessity. We now construct the graph, including its prescribed induced copy, from the numerical conditions alone.

== Two immediate constructions

For $a=1$ the covering bound forces $d=n-1$. Use a complete graph.

When $a>=3$ and $n=a(d+1)-1$, we have $d=2$. Use one five-cycle and $a-2$ triangles. Choose two nonadjacent cycle vertices and one vertex per triangle. Take a second vertex in $s-a=floor((a-1)/2) <= a-2$ of the triangles. This induces $Z(s,a)$ and the full graph has independence number $a$.

#pagebreak()
#section[2][Constructing the two-clique case]

We first record how to pass from edge counts to individual vertices. Partition the vertices into nonempty _cells_. Between two distinct cells of sizes $p,q$ we may specify any integer count from zero to $p q$. There are no edges within cells in this step.

#claim[Distribution lemma][If the sum of the incident counts at each cell is divisible by its size, the edges can be chosen so that all vertices within each cell have the same degree.]

*Proof.* Begin with arbitrary distinct pairs realizing each count. If two vertices $u,v$ of the same cell have $deg(u) >= deg(v)+2$, some neighbor $w$ of $u$ misses $v$. Replace $u w$ by $v w$. All counts stay fixed and the sum of squared degrees strictly decreases. On termination the degrees in each cell differ by at most one. Divisibility forces equality. #h(1fr)$square$

When $a=2$, work in the complement $H$. We need a triangle-free graph of degree $r=n-d-1$ with an induced $K_(p,q)$ for $p=floor(s/2)$ and $q=s-p$. Taking the complement will then give exactly the desired graph.

== Even order

Write $n=2h$. We have $q <= s-1 <= r <= h$ by the definition of $s$ and the covering bound. Use a bipartite graph on two sides of size $h$. Split off $p$ vertices on the left and $q$ on the right. Prescribe the following counts.
#data(3,
  table.header([*Left / right*], [Selected $q$], [Other $h-q$]),
  table.hline(stroke: 0.5pt + rule),
  [Selected $p$], $p q$, $p(r-q)$,
  [Other $h-p$], $q(r-p)$, $r(h-s)+p q$,
)
All counts are nonnegative and fit. The unused capacity at bottom right is $(h-r)(h-s)$. Each cell has average degree $r$. Apply the distribution lemma. The selected rectangle is complete.

== Odd order

Parity gives $r=2k$ with $k >= 1$. As $5k <= n$, write $n=5k+2u+epsilon$ with $u>=0$ integral and $epsilon in {0,1}$. Take five independent cells in cyclic order and join only consecutive cells.
#data(3,
  table.header([*Cell*], [*Size*], [*Count to next cell*]),
  table.hline(stroke: 0.5pt + rule),
  $A$, $k$, $k(k+epsilon)$,
  $B$, $k+epsilon$, $k(k+epsilon)$,
  $C$, $k+u+epsilon$, $k(k+2u+epsilon)$,
  $D$, $k+u$, $k(k-epsilon)$,
  $E$, $k-epsilon$, $k(k-epsilon)$,
)
The last size is positive since $epsilon=1$ forces $k$ even. The counts fit, with slack $u(u+epsilon)$ on $C D$. The incident sum at each cell equals $2k$ times its size. Distribute as above. The cycle of cells excludes triangles. Both pairs incident to $A$ are complete, so $A$ and $B union E$ induce $K_(k,2k)$. Since $s <= 2k+1$, we can restrict this to $K_(p,q)$.

*Example.* For $(11,6,2)$ we have $k=2$, $u=0$ and $epsilon=1$. The cell sizes are $2,3,3,2,1$ and the cyclic edge counts are $6,6,6,2,2$. Select $A$ and $B$ to get the desired $K_(2,3)$. Its complement is the union of an edge and a triangle.

#pagebreak()
#section[3][Reserving the induced graph]

We are left with $a >= 3$ and $n != a(d+1)-1$. Write $y=n-s$. Make two rows of $a$ cells each. In the first, choose balanced sizes $x_1 <= dots.c <= x_a$ summing to $s$. In the second, choose balanced sizes $y_1 >= dots.c >= y_a$ summing to $y$. Write $X_i,Y_i$ for the corresponding cells. The columns have balanced sizes $z_i=x_i+y_i$. Indeed, the larger entries in the top row occupy a suffix and those in the bottom row a prefix. Either these sets are disjoint or their union covers all indices.

Make each column a clique. This bounds the independence number by $a$. To keep $Z(s,a)$ on the first row, the only remaining permitted pairs are
$ X_i Y_j quad "and" quad Y_i Y_j quad (i != j). $
Each vertex in column $i$ needs $d+1-z_i$ more edges. This is nonnegative by balance and $n<=a(d+1)$. A cell has _demand_ equal to its size times this remaining degree. Each allowed pair has _capacity_ equal to the product of the two sizes.

== Two degrees suffice

A fractional graph assigns weights in $[0,1]$ to vertex pairs, and degree is the incident sum. We keep the column edges at one and the forbidden pairs at zero.

We will construct a fractional graph of degree $y$ on these rows. Since $d <= y$, this handles the upper endpoint. If $d<y$, then $s=floor(n/2)$ and $y-s in {0,1}$. In this case we will also construct a fractional graph on the same cells of degree $d_0 <= d$. Interpolating with weight $(d-d_0)/(y-d_0)$ on the upper endpoint gives degree $d$.

To use this plan we need to convert fractional totals into integer counts between cells. The sum of demands at the target degree is $n d - sum_i z_i (z_i-1)$, which is even. Sections 3 and 4 show why this suffices. We require no parity at the intermediate endpoints.

== The cut criterion

Let $V$ be the set of cells. Write $b_v$ for the demand and $c_(u v)=c_(v u)$ for the capacity, zero for loops and forbidden pairs. Write $b(S)=sum_(v in S)b_v$, $c(v,S)=sum_(u in S)c_(v u)$ and $c(U,S)=sum_(v in U)c(v,S)$. Fractional totals exist exactly when every $S subset.eq V$ satisfies
#eq[1][$ display(b(S) <= sum_(v in S) c(v,S) + sum_(v in V without S) min{b_v,c(v,S)}.) $]
Necessity follows by counting contributions to $S$, with internal capacities counted twice.

For sufficiency, use the bipartite double cover. Put arcs of capacity $b_v$ from a source to each left copy and from each right copy to a sink. From left $u$ to right $v$ put capacity $c_(u v)$. For source-side sets $S,T$ on the left and right, respectively, the required cut bound for sending all $b(V)$ units is
#eq[2][$ b(S)-b(T) <= c(S,V without T). $]

It is enough to consider disjoint $S,T$. Removing $I=S inter T$ from both leaves the left side unchanged. The new term $c(S without I,I)$ is at most the removed $c(I,V without T)$ by symmetry. For disjoint sets, minimize $b(T)+c(S,V without T)$ over $T subset.eq V without S$. Each cell outside $S$ contributes the smaller of its demand and capacity to $S$. This gives precisely the right side of (1).

#pagebreak()
#section[4][Making the counts integral]

By the max-flow min-cut theorem and integrality, (2) gives an integer flow saturating both copies of every demand. Average the loads on the two orientations of each pair. Each cell keeps its required sum and every undirected weight lies within capacity. This proves the criterion and gives weights that are multiples of one half.

== Pairing the odd circuits

Consider the edges with nonintegral weight. Each cell has even degree in this auxiliary graph, since its demand is integral. The total number of these edges is even, since twice the sum of all weights equals the even demand sum $b(V)$.

Take one Euler circuit per nonempty component. On any even circuit alternately add and subtract one half. The changes cancel at each cell. No nonintegral weight is at a capacity boundary.

Odd circuits occur in pairs. Each meets the second row, since every allowed edge does. Start each circuit at a second-row cell. The two starting cells are in distinct components. Their joining edge therefore has integral weight, and it has positive capacity because the second row is complete.

#image("circuits.pdf", width: 97%, alt: "Increasing the edge between two triangles by one allows alternating half-unit changes, preserving degree one at all six cells.")
#cap[2][The weighted degree at each vertex stays one. Raising the central weight from zero to one allows the two adjacent weights on each triangle to drop to zero.]

Increase the joining weight by one if possible, otherwise decrease it by one. Alternate half-unit changes on each circuit, starting and ending with the sign opposite to the joining change. At each starting cell the two changes cancel the joining change. All other changes cancel in pairs. This makes every weight integral.

Apply the distribution lemma to the additional edges and restore the column cliques. Thus fractional existence at the target degree suffices. In either endpoint argument we may pass back from fractional cell totals to vertex pairs simply by spreading each total uniformly.

== Setting the low degree

Assume $d<y$, so $y-s in {0,1}$. Set $k=ceil(n/a)$ and $t=a k-n$. There are $t$ short columns of size $k-1$ and $a-t$ long columns of size $k$. Both rows use only $floor(s/a)$ and $floor(s/a)+1$, so each column splits as evenly as possible.

Take $d_0=k-1$ if $t != 1$, and $d_0=k$ if $t=1$. The covering bound gives $d>=k-1$. When $t=1$, equality would be the case $n=a(d+1)-1$ already handled. Hence $d_0<=d$ throughout.

*Why use fractions?* In Figure 1, $k=5$ and $t=1$, so $d_0=5$. No 5-regular graph exists on 19 vertices because the degree sum would be odd. We can still mix a fractional graph of degree five with one of degree ten in the proportions $4:1$. This gives degree six, where rounding works.

#pagebreak()
#section[5][A matching at the low degree]

Write $r_i=d_0+1-z_i$ and let $P,Q$ be the total demands in the first and second rows. The demands in column $i$ are $x_i r_i$ and $y_i r_i$. All $r_i$ are at most one, except possibly a single short column where $r_i=2$. We claim it suffices that
#eq[3][$ z_i r_i <= P <= Q quad "for every" i. $]

== A weighted form of Hall's condition

In the bipartite double cover replace each cell on each side by one copy per unit of demand. Join all copies across allowed pairs. Any perfect matching respects the original capacities. Indeed each allowed pair has capacity at least the smaller of its demands, as one of its columns has residual degree at most one. Average the matching with its transpose to obtain fractional weights.

By Hall's theorem it suffices to check $b(S)<=b(N(S))$ for sets of cells in the undirected graph of allowed pairs. A subset of copies has the same neighbors as all copies of the cells it represents. We need only check independent sets of cells. For any $S$, the set $R=S without N(S)$ is independent. Its neighbors lie outside $S$, while $S without R$ already lies in $N(S)$. Thus the inequality for $R$ implies the one for $S$.

There are three nonempty possibilities for an independent set.

- Two or more first-row cells see the full second row, which supplies $Q>=P$.
- A single $X_i$ sees the second row except $Y_i$. Its demand fits since $z_i r_i <= Q$.
- A set containing $Y_i$ lies in its column and sees every other column. Its demand is at most $P$, and the others supply at least $P+Q-P=Q$.

== Checking the totals

Let $A,B$ count the first- and second-row vertices in short columns. Then $0<=B-A<=1$. If the short size is even, each short column splits evenly. Otherwise every long column splits evenly, giving $B-A=y-s$.

If $t != 1$, then $P=A$ and $Q=B$. For $t=0$ all demands vanish. For $t>=2$, the sum $A+B=t(k-1)$ and $B-A<=1$ give $P>=k-1$, the largest column demand.

If $t=1$, then $P=s+A$ and $Q=y+B$. We have $2s>=n-1=a k-2>=3k-2$ and $2A>=k-2$. Thus $P>=2(k-1)$, covering both the short column demand $2(k-1)$ and the long column demand $k$ since $k>=2$. This proves (3) and supplies the low endpoint.

== The upper endpoint in the complement

We now allow all $3<=a<=s<=y$. In the complement we seek degree $r=s-1$, corresponding to degree $y$ in the original graph. Keep every column independent and put in all edges between distinct first-row cells. A vertex of $X_i$ already sees $s-x_i$ vertices. It needs $x_i-1$ more. Each second-row vertex needs $r$. The remaining allowed pairs are exactly those of Section 3.

Put $u=floor(s/a)$, $L=ceil(y/a)$, $E_i=x_i (x_i-1)$ and $E=sum_i E_i$. The demands of $X_i$ and $Y_i$ are $E_i$ and $r y_i$, respectively. Balance and $a>=3$ give
#eq[4][$ x_i-1 <= u <= y_j, quad L <= y/2, quad y-y_i >= x_i-1. $]

#pagebreak()
#section[6][Checking the cuts at the upper endpoint]

To verify (1) fix a set $S$ of cells and put $J={j : Y_j in S}$. If $J$ is empty, each $Y_j$ contributes its full capacity to $S$ because this is at most $y_j (s-x_j)<=r y_j$. These contributions cover the demands of the selected $X_i$ since $x_i (y-y_i)>=E_i$.

If $J$ contains a $j != i$, adding $X_i$ increases the right side of (1) by at least $x_i y_j >= E_i$ from the already selected $Y_j$ alone. No other contribution decreases. Thus we need only check a nonempty selection of second-row cells alone and the sets $lr({X_j,Y_j})$.

== Two or more second-row cells

Take $S={Y_j : j in J}$ with $abs(J)>=2$. Put $q=sum_(j in J)y_j$ and $h=y-q$. All first-row demands contribute in full by (4). The required inequality becomes
#eq[5][$ display(q r <= E + sum_(j in J) y_j (q-y_j) + h min(r,q).) $]

*The full row.* Let $m=floor(y/a)$. The product $(w-m)(w-m-1)$ is nonnegative for any integer $w$, so
$ w(w-1)>=2m w-m(m+1). $
Equality holds at every $y_i$. Sum these equalities and subtract the corresponding lower bounds at the $x_i$ to get
$ sum_i y_i (y_i-1)-E <= 2m (y-s) <= y(y-s). $
Using $r=s-1$, we obtain
#eq[6][$ display(sum_i y_i (r-y+y_i) <= E.) $]
The factors $r-y+y_i$ are integers differing by at most one. They cannot include both a positive and a negative value. Thus (6) also bounds the sum over any subset, using $E>=0$ if all factors are nonpositive.

*If $q<=r$ or $h=0$,* substitute $h=y-q$ into (5). The resulting inequality is the subset bound just proved.

*If $q>r$ and $h>=L$,* the internal contribution is at least $q(q-L)$. This covers $r(q-h)$ because $q>=L$, $h>=L$ and $q>r$.

*If $q>r$ and $0<h<L$,* each omitted cell has size at least $L-1$, so $h=L-1$. All cells in the row have size $h$ or $h+1$, giving $q>=2h$. Write $z=q-r>=1$. Replacing each selected size in the factor $q-y_j$ by $h+1$ bounds the internal contribution plus $h r$ minus $q r$ from below by
$ q(q-h-1)+h r-q r=(z-1)q-z h. $
This is nonnegative for $z>=2$. When $z=1$ the possible deficit is $h$. Any selected cell of size $h$ improves the bound by $h$. Otherwise at least two cells have size $h+1$, so $y-a=sum_i (y_i-1)>=2h$. Now $s=q=y-h$ implies $s-a>=h$. Since $x_i (x_i-1)>=2(x_i-1)$, we obtain
$ E >= 2(s-a) >= 2h. $
This covers the deficit and proves (5).

#pagebreak()
#section[7][One second-row cell]

Let $v=y_j$. For the singleton $S={Y_j}$, condition (1) becomes
#eq[7][$ v r <= E-E_j+(y-v) min(r,v). $]
If $v>=r$, use $y>=2v$. Otherwise put $t=y-s$. We need $v(v-1-t)<=E-E_j$.

*Equal row totals.* If $t=0$, some $i!=j$ has $x_i>=v$. Otherwise all other $x_i$ are at most $v-1$ and balance gives $x_j<=v$. As each $y_i>=v-1$, we have $x_i<=y_i$ in every column. Equal totals force equality everywhere. Column $j$ would exceed every other column by at least two, contradicting column balance. Thus $E-E_j>=v(v-1)$.

*Unequal totals.* For $t>=1$, we have $E-E_j>=(a-1)u(u-1)>=2u(u-1)$. If $v<=u+1$, then $v(v-1-t)<=(u+1)(u-1)<=2u(u-1)$. Otherwise write $v=u+1+b$ for $b>=1$. Since $v<=ceil((s+t)/a)$ and $s<=a u+a-1$, we get $t>=a(b-1)+2>=2b$. Hence
$ v(v-1-t)<=(u+1+b)(u-b)=u(u+1)-b(b+1)<=2u(u-1), $
where the last step uses $b(b+1)>=2$ and $(u-1)(u-2)>=0$. This proves (7).

== Both cells of the same column

For $S={X_j,Y_j}$ we need
$ v r+E_j <= E-E_j+(y-v) min(r,v+x_j). $
If $v+x_j<=r$, use (7) and $x_j (y-v)>=E_j$. Otherwise we need $2E_j-E<=(y-2v)r$. On the left we have
$ 2E_j-E<=u(u+1)-(a-1)u(u-1)<=u(3-u)<=2. $
Since $r>=2$ and $y>=2v$, only $y=2v$ remains. At least two other cells have size at least $v-1$, forcing $v<=2$. As $3<=s<=y$, this gives $v=2$ and $y=4$. If $x_j>=2$, column $j$ has size at least four and the other columns at least three. Then $n>=10$, contradicting $s+y<=8$. Thus $x_j=1$ and $E_j=0$, proving the final inequality.

All cuts hold. Spread the fractional totals uniformly and take the complement to get degree $y$. Interpolate if needed, then round and distribute at degree $d$. The column cliques bound independence by $a$. The first row induces $Z(s,a)$, so choosing one vertex from each of its $a$ nonempty parts gives equality. This proves both theorems. #h(1fr)$square$

== Scope and verification

#block[
  #set text(size: 10.3pt)
  #set par(leading: 0.48em, spacing: 1em)
  David Galvin and Phillip Marmorino, #web(original)[_Counting independent sets in regular graphs with bounded independence number_], arXiv:2410.19959v1 (2024), Question 6.3, p. 28. The induced copy alone gives $product_i (1+x_i)$ independent sets, where $x_i$ are the part sizes. This counts the empty set. Maximizing the total is a separate question.

  For earlier constructions and regular Turán results see #web(repo + "/blob/main/results/induced-zykov/SOURCES.md")[the source notes]. The double cover follows the standard fractional matching argument in #web("https://personal.math.ubc.ca/~anstee/math523/523fractionalmatching.pdf")[R. Anstee’s lecture notes].

  #web(formal)[Lean checks both theorems] with mathlib graph definitions. The #web(entry)[accompanying code] constructs and checks individual graphs. Will Hamlin used OpenAI Codex for research, proof writing and verification. This note has had no external review and makes no claim of priority.
]
