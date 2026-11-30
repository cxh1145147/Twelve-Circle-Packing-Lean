# Six-Point Strips for Twelve Separated Points in a Square: Classification and Rigidity of Seven Oriented Patterns

**Abstract.** Let twelve points lie in the closed square $[0,15]^2$ with pairwise squared Euclidean distance at least $34$. Partition the square into nine $5 \times 5$ cells. We prove that if all nine cells are nonempty and every row and column contains four points, then six distinct points project onto one of the coordinate axes within a closed interval of width $5$. The proof starts from $48$ oriented occupancy patterns, eliminates $14$ by shared-vertex conflicts, and reduces the remaining $34$ under the symmetries of the square to eight representatives. One representative is excluded by a four-point obstruction; of the remaining seven, three yield contradictions and four exhibit explicit six-point witnesses. This is a deterministic computer-assisted proof with exact rational arithmetic. An independent integer verifier checks the recurrence displayed in Section 4; a fifteen-edge contact path turns its error bounds into exact positions. Lean proves the same strip theorem by a different route, using local geometric arguments and alternative certificates. It does not check the displayed recurrence tables row by row. We conclude by explaining how this theorem combines with the five-point row/column and empty-cell cases to recover the known optimal radius and uniqueness, up to square symmetries and relabeling, for twelve congruent disks in a square, and we compare our approach with the computer-assisted proof of Peikert et al.

## 1. Problem Formulation, Indexing, and Main Theorem

A subset $S \subseteq \{0,\ldots,11\}$ with $|S|=6$ is called a **six-point witness for a vertical strip of width $w$** if there exists $a \in \mathbb{R}$ such that $a \le x_i \le a+w$ for all $i \in S$; a horizontal strip is defined analogously in terms of $y_i$. Writing $P_i = (x_i, y_i)$, we assume throughout that

$$P_i \in [0,15]^2, \qquad \lVert P_i - P_j\rVert_2^2 \ge 34 \quad (i \ne j).$$

Each coordinate axis is partitioned unambiguously into $[0,5]$, $(5,10]$, and $(10,15]$. Cell $(c,r)$ has lower-left corner $(5c, 5r)$ for $c,r \in \{0,1,2\}$. All geometric arguments below rely solely on **closed** boxes; consequently, our theorem also applies to configurations that already carry cell labels and satisfy only the corresponding closed-box bounds. Points are indexed from the bottom row to the top row, from left to right within each row, and in nondecreasing order of $x$-coordinate within any two-point cell. Points are permitted to lie on cell boundaries, and pairs of points are allowed to attain equality in the distance bound.

**Theorem 1 (Six-point localization without empty cells).** Suppose all nine cells are nonempty and every row and column contains four points. Then there exists a horizontal or vertical six-point strip of width $5$. Specifically, set $S = \{0,1,4,5,8,9\}$, $U = \{0,1,2,3,4,6\}$, $V = \{0,1,2,3,4,5\}$, and $T = \{5,7,8,9,10,11\}$. Table 1 lists the conclusions for all eight symmetry representatives in the canonical point indexing of each representative, where $h = x_6 - x_5$ and $v = |y_6 - y_5|$ in `A3` and `A4`.

**Table 1. Nonempty-cell representatives and explicit six-point witnesses.**

| Representative | Code (bot/mid/top) | Orbit size | Conclusion |
|---|---|---:|---|
| `A1` | `112/121/211` | 2 | Impossible |
| `A2` | `112/121/311` | 4 | Impossible |
| `A3` | `112/131/211` | 2 | $x(S) \subset [0,5]$ if $h \ge v$; $y(U) \subset [0,5]$ if $h \le v$ |
| `A4` | `113/121/311` | 2 | $x(S) \subset [0,5]$ if $h \ge v$; $y(V) \subset [0,5]$ if $h \le v$ |
| `B1` | `112/211/131` | 8 | $x(S) \subset [0,5]$ |
| `B2` | `112/311/131` | 4 | Impossible |
| `B3` | `113/211/131` | 8 | $y(T) \subset [10,15]$ |
| Eighth rep. | `113/311/131` | 4 | Impossible |

Here $x(S)$ denotes $\{x_i : i \in S\}$ (and similarly for $y$). Every realizable representative in Table 1 admits configurations satisfying its specified closed boxes that attain both endpoints of the indicated interval. Indeed, width $5$ is sharp for six points: subdividing the height interval $[0,15]$ into five subintervals of length $3$, any six points include two whose vertical separation is at most $3$, forcing their horizontal separation to be at least $\sqrt{34 - 3^2} = 5$. Interchanging the axes yields the same lower bound for the vertical span.

## 2. Finite Classification: Why Exactly These Eight Patterns

If two points lie in the same closed $5 \times 5$ cell, their difference along each axis has absolute value at most $5$, so along the other axis their separation is at least $\sqrt{34 - 25} = 3$. No three points can share a cell, since ordering them by $x$-coordinate would create two gaps of at least $3$, exceeding width $5$. In any two-point cell, the left point has local $x$-coordinate in $[0,2]$ and the right point in $[3,5]$; one of their local $y$-coordinates lies in $[0,2]$ and the other in $[3,5]$. Accordingly, we encode a cell by `1` for a single point ranging over the full cell; `2` for a lower-left/upper-right pair; and `3` for an upper-left/lower-right pair. Each corner box is a closed square of side length $2$.

When a row of three nonempty cells has total occupancy $4$, its cell counts must be $(2,1,1)$ in some order. Applying the same condition to columns shows that the positions of the three two-point cells form a $3 \times 3$ permutation matrix. Choosing one of the $3!$ permutations and independently choosing orientation `2` or `3` in each row yields $48$ patterns. If two distinct two-point cells occupy a common cell vertex, the two points assigned to the corner boxes at that vertex differ by at most $4$ along each axis, giving squared distance at most $32 < 34$. The remaining types can be enumerated by the following enumeration, which uses only cell labels:

1. Let $\pi$ range over the permutations of $\{0,1,2\}$ and let $b_r \in \{0,1\}$ independently for $r = 0,1,2$. Place digit $2+b_r$ at $(c,r) = (\pi(r), r)$ and record the two corner vertices $(c, r+b_r)$ and $(c+1, r+1-b_r)$.
2. Discard any pattern whose six recorded vertices are not distinct. Otherwise, apply the eight symmetries of the square (identity or axis swap, composed with independent reflections in each axis) and take the lexicographically smallest nine-character code among the eight images as the orbit key. Single-axis reflections swap `2` and `3`, whereas transposition and the double reflection preserve the orientation digits.
3. Counting patterns by orbit key produces the third column of Table 1: $2+4+2+2+8+4+8+4 = 34$. For example, the other image of `A1` is `311/131/113`; the remaining $48 - 34 = 14$ patterns are ruled out by shared-vertex conflicts.

Symmetries of the square act on the **labeled boxes together with the points inside them**. When transposing a cell of orientation `3`, the former right point becomes the new left point; single-axis reflections likewise re-index points according to the transformed cells. This induces a permutation of the twelve point indices, allowing any six-point strip in a representative to be transported invertibly back to the original point labels. Under a reflection $z \mapsto 15-z$ on one axis, the preimage of $[a, a+w]$ is $[15-a-w, 15-a]$. Throughout, one never needs to re-assign points lying on grid lines after reflection.

**Four-point obstruction for the eighth representative.** Interchange the $x$- and $y$-axes and select original indices $6, 5, 10, 2$, denoted respectively by $p, A, B, C$. From the cell boxes we have $p \in [5,10]^2$, while the remaining three boxes are $[5,7]\times[3,5]$, $[10,12]\times[8,10]$, and $[3,5]\times[10,12]$. Rescale all coordinates by $2$ and partition the central box into unit subsquares. Between a subsquare $[i,i+1]\times[j,j+1]$ and any scaled neighboring box $[l,h']\times[d,u]$, the squared distance between arbitrary points is at most

$$D = \max(|i+1-l|, |i-h'|)^2 + \max(|j+1-d|, |j-u|)^2.$$

Taking the minimum of $D$ over the three neighboring boxes and then the maximum over the ten subsquares $i = 10,\ldots,19$ in row $j$, we obtain for $j = 10,\ldots,19$ the bounds $125, 117, 113, 113, 117, 125, 128, 113, 109, 106$. Every value is strictly less than $4 \cdot 34 = 136$. Thus, regardless of which subsquare contains $p$, at least one neighbor lies strictly too close to it. This settles the eighth representative; the remaining seven are treated below.

## 3. Equality Mechanism: A Fifteen-Step Reflected Polygonal Path

Define the candidate set $Q = \{(5a, 3b) : 0 \le a \le 3,\ 0 \le b \le 5,\ a+b \equiv 0 \pmod{2}\}$, where $a,b \in \mathbb{Z}$. Any two points in the same layer have horizontal distance $10$; points in adjacent layers have horizontal distance at least $5$ and vertical distance $3$; points separated by two or more layers have vertical distance at least $6$. Hence the minimum squared distance in $Q$ is exactly $34$.

**Lemma 2 (Local rigidity).** Fix an indexing of the twelve points of $Q$, denoted $Q_i$. If $r = \max_i \lVert P_i - Q_i\rVert_\infty < 1/20$, then $P_i = Q_i$ for all $i$. This conclusion is invariant under symmetries of the square and under re-indexing.

![Original point indices for the half-branch of A3 with larger horizontal separation. The shaded strip is the six-point band from x = 0 to 5; starting from point 0 toward point 1 and reflecting off the walls, fifteen contact segments traverse the configuration and terminate at point 11.](figures/n12-strip-contact-path.svg){width=57%}

**Proof.** Write the polygonal path in lattice coordinates $(a,b)$ (the actual edge vectors are $(\pm 5, \pm 3)$):

```text
(0,0) (1,1) (2,2) (3,3) (2,4) (1,5) (0,4) (1,3)
(2,2) (3,1) (2,0) (1,1) (0,2) (1,3) (2,4) (3,5)
```

Set $d_i = P_i - Q_i$. Expanding $34 \le \lVert Q_j - Q_i + d_j - d_i\rVert_2^2$ along each edge with $e = Q_j - Q_i$ gives $e \cdot d_j \ge e \cdot d_i - 4r^2$. Continuing straight through an interior vertex leaves the directional projection unchanged. At a reflection against the right wall $x=15$, the horizontal component flips from $+5$ to $-5$; since $d_x \le 0$ on the right wall, the outgoing projection is greater than or equal to the incoming one. The other three walls behave identically. Moreover, the projection at the starting vertex $(0,0)$ is nonnegative, and at the terminal vertex $(3,5)$ it is nonpositive. Accumulating at most fifteen steps from either endpoint shows that at every edge-endpoint, the corresponding projection lies in $[-60r^2, 60r^2]$.

Each of the four interior points is visited twice, once along each slope. At each of the six non-corner boundary points, the incoming and outgoing edges have opposite slopes. Consequently, at all ten of these points both $|5d_x + 3d_y|$ and $|5d_x - 3d_y|$ are at most $60r^2$. At the two corner endpoints there is only one edge projection, but its two terms share the same sign. Adding and subtracting, or using like signs, yields $|d_x| \le 12r^2$ and $|d_y| \le 20r^2$ at every point. Thus $r \le 20r^2$, which together with $r < 1/20$ forces $r = 0$. □

## 4. Unified Proof for the Seven Patterns

**Scope of the computation.** The paper recurrence below uses $H=1000$. Its eight branch runs take at most 41 rounds; the four surviving runs end at $R=33,37,42,26$. These are outputs of the standalone integer verifier `verify/verify_n12_seven.py`. In contrast, Lean proves the strip conclusions for `A1`, `A2`, `B2`, and `B3` by local geometry. For `A3`, `A4`, and `B1` it checks five different tables at scale $120{,}000$, with different case splits. The correspondence is at the level of the strip theorem, not at the level of the rows or stopping values of Lemma 3.

In `A3` and `A4`, transposing the square and re-indexing by cell preserves the pattern code and exchanges $h$ and $v$. It therefore suffices to treat the closed half-branch $h \ge v$, as the other closed branch $h \le v$ follows by transposition. Pattern `B1` is split into two closed cases, $x_6 \le 8$ and $x_6 \ge 8$. The four branches to be localized use the reference configurations $L = (L_i)$ listed below in original point order $0,\ldots,11$. Note that these reference coordinates serve purely as centers for **measuring errors**, not as assumptions that points lie near them.

| Branch | $x$-coordinate sequence | $y$-coordinate sequence |
|---|---|---|
| `A3` ($h \ge v$); `B1` ($x_6 \ge 8$) | 0,5,10,15,0,5,10,15,0,5,10,15 | 0,3,0,3,6,9,6,9,12,15,12,15 |
| `A4` ($h \ge v$) | 0,5,10,15,0,5,10,15,0,5,10,15 | 3,0,3,0,9,6,9,6,15,12,15,12 |
| `B3` | 3,9,12,15,0,3,6,15,0,6,9,12 | 0,0,5,0,5,10,5,10,15,15,10,15 |

As unlabeled point sets, these three sequences are $Q$, its reflection across $y = 15/2$, and its image under $(x,y) \mapsto (y, 15-x)$, respectively. The following arithmetic lemma is used only to rule out infeasible closed-box patterns or to contract the maximum coordinate error below $1/20$.

**Lemma 3 (Finite rational localization).** Let $H = 1000$, and express all coordinate differences and error bounds in units of $1/H$. Within the round counts given below, every branch terminates with the listed contradiction or error bound $R$ satisfying $H \max_i \lVert P_i - L_i\rVert_\infty \le R$.

| Branch | Rounds | Conclusion |
|---|---:|---|
| `A1` | 5 | Both coordinate differences of points $5,6$ have absolute value at most $3862$. |
| `A2` | 7 | The recurrence gives the diagonal upper bound $U_{(1,0)}(9,9)=-16$. |
| `A3`, $h \ge v$ | 30 | $R = 33$. |
| `A4`, $h \ge v$ | 41 | $R = 37$. |
| `B1`, $x_6 \le 8$ | 8 | Points $2,3$ have $\Delta x \in [3000, 3508]$ and $\lvert \Delta y \rvert \le 4351$. |
| `B1`, $x_6 \ge 8$ | 24 | $R = 42$. |
| `B2` | 7 | The recurrence gives the diagonal upper bound $U_{(1,1)}(6,6)=-318$. |
| `B3` | 11 | $R = 26$. |

**Proof (recursive specification of the computation tables).** Set $z_i = H P_i$ for $i = 0,\ldots,11$, together with an auxiliary origin $z_{12} = 0$ used solely to track absolute positions. Consider the sixteen directions consisting of $(1,0),(0,1),(1,1),(1,-1),(5,3),(5,-3),(3,5),(3,-5)$ followed by their negatives in the same order. For each direction $e$, maintain an integer upper bound $U_e(i,j)$ on $e \cdot (z_j - z_i)$. Initially, $U_e(i,j)$ is the maximum projection of the scaled box $j$ along $e$ plus that of the scaled box $i$ along $-e$, with $U_e(i,i) = 0$. For rectangular boxes, the maximum projection is obtained simply by choosing the maximizing endpoint in each coordinate. In `B1`, box $6$ is split along $x = 8$ into the corresponding closed sub-boxes. The left-to-right pair in the central cell has negative slope in `A3` and positive slope in `A4`; hence the condition $h \ge v$ supplies upper bound $0$ on pair $(5,6)$ in direction $(-1,-1)$ for `A3` and $(-1,1)$ for `A4`, while simultaneously entering the reverse bound for the swapped pair.

In each round perform Step 1 first. Then, for each pair $i<j$ in lexicographic order, complete Steps 2–4 before moving to the next pair. Loop over indices in ascending order.

1. *Triangle closure.* For each direction $e$ and each intermediate index $p = 0,\ldots,12$, update in place for all $i,j$: $U_e(i,j) \gets \min(U_e(i,j), U_e(i,p) + U_e(p,j))$. If any diagonal entry becomes negative, report a contradiction.
2. *Distance separation.* Copy the sixteen current bounds for $(i,j)$. If the lower and upper bounds on any projection cross, report a contradiction. For real point pairs ($j \le 11$), process the $x$-axis and then the $y$-axis. If the difference along the active axis lies in $[l, h']$ and the orthogonal difference has magnitude at most $m$, set $g = \lfloor \sqrt{\max(0, 34H^2 - m^2)} \rfloor$, so the active difference has magnitude at least $g$. Both strict updates below are tested using the pre-update values $l, h'$:

   $$l > -g \implies l \gets \max(l, g), \qquad h' < g \implies h' \gets \min(h', -g).$$

   If both strict inequalities hold simultaneously, report a contradiction. Using strict tests preserves the negative-endpoint candidate when $l = -g$ and the positive-endpoint candidate when $h' = g$; in both endpoint cases the pair remains subject to all other constraints. The $y$-axis is processed using the updated $x$-bounds.
3. *Quadratic secant cut.* Let $w = z_j - z_i$, with updated coordinate intervals $[a,b]$ and $[c,d]$. Since $w_x^2 \le (a+b)w_x - ab$ on $[a,b]$ and analogously on $[c,d]$, any real point pair satisfies the secant inequality

   $$(-a-b, -c-d) \cdot w \le -34H^2 - ab - cd.$$

4. *Rational linear combination.* Consider each unordered pair of distinct directional rows once, or one directional row together with the secant cut, written $e \cdot w \le s$ and $f \cdot w \le t$. For every target direction $k$ with $\det(e,f) \ne 0$, compute $\lambda = \det(k,f)/\det(e,f)$ and $\mu = \det(e,k)/\det(e,f)$. Whenever $\lambda \ge 0$ and $\mu \ge 0$, tighten $U_k(i,j)$ using $\lceil \lambda s + \mu t \rceil$. Because $k = \lambda e + \mu f$, rounding up merely relaxes the upper bound and makes **no** integrality assumption on the real coordinates. All combinations for a fixed pair $(i,j)$ read from the bounds at the end of Step 2, take the minimum, write back simultaneously, and enforce $U_{-k}(j,i) = U_k(i,j)$. Pairs involving the auxiliary origin combine only the existing directional rows without invoking distance inference.

For example, for the two-point pair $\{2,3\}$ in the right branch of `B1`, both initial coordinate differences lie in $[1000, 5000]$. Step 2 uses the orthogonal bound $5000$ to raise both lower endpoints to $3000$. Step 3 produces the secant cut $-8000w_x - 8000w_y \le -64000000$. Multiplying by $5/8000$ and adding $2w_x \le 10000$ yields $-3w_x - 5w_y \le -30000$. Every update in the table is backed by an explicit rational derivation of this form.

For branches carrying a reference configuration, compute at the end of each round over the coordinate unit vectors $e \in \{(1,0),(0,1)\}$:

$$R = \max_{i,e} \bigl\{\, U_e(12,i) - H e \cdot L_i,\;\; H e \cdot L_i + U_e(i,12) \,\bigr\}.$$

Starting from the stated initial values and executing in the specified order, the first contradiction or first iterate with $20R < H$ gives the table of Lemma 3. The computation requires only the finite round counts shown. The accompanying integer verifier expands every intermediate index, secant endpoint, and nonnegative multiplier line by line, while the Lean formalization establishes the same nonempty-cell strip theorem using the local geometry and alternative certificates summarized in the Appendix. □

**Completion of the proof of Theorem 1.** For `A1` we have $2(3862)^2 < 34H^2$; `A2` and `B2` produce strictly negative diagonal bounds; and the left branch of `B1` satisfies $3508^2 + 4351^2 < 34H^2$. The repeated indices in `A2` and `B2` are intentional: for any feasible configuration, $e\cdot(z_i-z_i)=0\le U_e(i,i)$. A negative diagonal upper bound therefore rules out the branch; it does not describe a negative distance. All four exclusions are strict. The remaining four branches achieve $R \le 42 < 50 = H/20$, so Lemma 2 forces $P_i = L_i$ for all $i$. Reading columns directly from the reference configurations yields $x(S)$ in `A3`, `A4`, `B1` and $y(T)$ in `B3`. For $h \le v$, transpose first. The vertical strip $0\le x'\le5$ in the transposed coordinates pulls back to the horizontal strip $0\le y\le5$ in the original coordinates. Its labels are $U$ in `A3`, where transposition reverses the order of the central pair, and $V$ in `A4`, where it preserves that order. Each reference configuration lies inside the prescribed closed boxes and is isometric to $Q$, confirming realizability at equality. Section 2 transports the witnesses back to every oriented code. □

## 5. A Table-Free Check: Common Slack for `A1` and `A2`

The infeasibility of `A1` and `A2` can also be read directly from two-point cells without long recurrence tables. Points in the same row are horizontally separated by at least $3$, and points in the same column are vertically separated by at least $3$. Inside any two-point cell, the absolute coordinate differences $s,t \in [3,5]$ satisfy $34 \le s^2 + t^2 \le 8(s+t) - 30$, whence $s+t \ge 8$. Consider the following four pairs of one-sided offsets:

$$(y_1, y_2), \qquad (15 - x_3, 15 - x_7), \qquad (x_1 - 5, x_5 - 5), \qquad (10 - y_6, 10 - y_7).$$

Let $M$ be the maximum of these eight quantities. The four lying in two-point corner boxes are at most $2$; the other four satisfy $y_1 \le 4$, $x_7 \ge 11$, $x_1 \le 9$, and $y_7 \ge 6$ by two consecutive steps along their row or column. Thus $M \le 4$. Each pair forces an orthogonal coordinate separation of at least $F = \sqrt{34 - M^2}$; the cell order fixes signs, giving $x_2 - x_1,\ y_7 - y_3,\ y_5 - y_1,\ x_7 - x_6 \ge F$ in turn. Applying $s+t \ge 8$ to the lower-right pair $\{2,3\}$ and the central pair $\{5,6\}$ gives

$$\begin{aligned}
(x_1 - 5) + (10 - y_7) + y_2 + (15 - x_3) &\le 12 - 2F,\\
y_1 + (15 - x_7) + (x_5 - 5) + (10 - y_6) &\le 12 - 2F.
\end{aligned}$$

Because all eight offsets are nonnegative, $M \le 12 - 2F$. Squaring yields $5M^2 - 24M + 8 \ge 0$; since this convex quadratic is negative at $M = 1/2$ and at $M = 4$, we obtain $M < 1/2$ and hence $F > 29/5$.

In `A1`, we have $x_0, x_4 < 5/2$ and $x_8 \le 2$, so both vertical steps between $0,4,8$ exceed $21/4$ (since $(5/2)^2 + (21/4)^2 < 34$). Combined with $y_8 \le 12$, this gives $y_0 < 3/2$, making $\lVert P_1 - P_0\rVert_2^2 < (11/2)^2 + (3/2)^2 < 34$. In `A2`, we have $y_5 > 29/5$ and $x_6 < 46/5$. The horizontal gap between $5$ and $9$ and the vertical gap between $6$ and $9$ are each at most $5/2$, so their orthogonal separations exceed $26/5$, forcing $y_9 > 11$ and $x_9 < 4$. Since $P_8 \in [0,2] \times [13,15]$, it follows that $\lVert P_9 - P_8\rVert_2^2 < 32$. This furnishes two independent hand-checkable contradictions.

## 6. Interface with the Global Twelve-Circle Problem

This section describes two additional geometric results used in the global corollary; the theorems of Sections 1–5 do not presuppose them. Set $W = 5 + 1/6000$. The **five-point row/column theorem** asserts that whenever any of the three grid rows or three grid columns contains at least five points, some coordinate axis already admits a six-point strip of width at most $W$. Its bottom-row proof uses a separate rational-inequality certificate covering $195$ reflection representatives. If neither axis admits such a strip, every band contains at most four points; with twelve points in total, every row and column contains exactly four points.

If any cell is then empty, the remaining two cells in its row and in its column must all be two-point cells. Two empty cells would necessarily occupy distinct rows and columns, forcing a third empty cell; the three empty cells would then form a permutation matrix while the remaining six cells are all two-point cells. Geometrically, however, each $2 \times 2$ block of cells can contain at most two two-point cells (the L-shaped triple-exclusion lemma), so in the hypothetical three-empty-cell pattern each block must contain at least two empty cells. Counting with multiplicity across the four blocks would require at least eight empty-cell incidences. A single empty center cell contributes $4$ incidences, so two corner empty cells plus an empty center would yield only $1+1+4=6$ incidences; when the center is nonempty, three empty cells contribute at most $2$ incidences each, again at most $6$. Consequently, there is a unique empty cell, and the four cells sharing neither its row nor its column each contain one point. Each of the nine possible positions for the empty cell leaves four two-point cells, each with two possible orientations, yielding $144$ codes. The **empty-cell geometry theorem** eliminates corner-empty patterns and produces width-$W$ strips in the edge-middle and center-empty cases. The nonempty-cell case is handled by Theorem 1. Complete source code for both auxiliary theorems and the five-point certificates accompany the paper; note that $195$, $144$, and $48$ count distinct combinatorial objects and should not be conflated with search-tree sizes at the same stage.

The five-point and empty-cell results are invoked here as companion theorems. The appendix gives their Lean declarations, source files, and a command that checks them as dependencies of the global theorem. Their final steps are as follows:

- **Five-point bottom row.** Under the contradiction hypothesis of no width-$W$ strip, any two adjacent bands contain at most eight points (nine-point rectangle lemma). With five points in the bottom row, the row occupancies can only be $(5,2,5)$ or $(5,3,4)$, and the column occupancies can only be $(4,4,4)$, $(5,2,5)$, $(5,3,4)$, or $(4,3,5)$. Filtering nine-digit codes by occupancy, shared-vertex conflicts, and the L-shaped obstruction leaves $160$ and $222$ patterns in the two row-occupancy cases, reducing under left–right reflection to $82$ and $113$ classes ($195$ representatives). Of these $195$ classes, $148$ require no case split, $42$ split into two leaves, and $5$ split into three leaves. Among the $247$ closed leaves, $219$ terminate in a strict pairwise-distance contradiction, $10$ yield $0 \le -1$ or a stronger linear contradiction, and $18$ enter the rigidity neighborhood of Lemma 2. The canonical configuration recovered in the latter case has six points in $x \in [0,5]$, and reflection or axis transposition returns the corresponding strip witness. The $18{,}894$ certificate rows record initial and branch bounds, sign deductions from the distance constraint, secant cuts, nonnegative rational combinations, and terminal checks. Reductions for the middle row and remaining rows/columns appear in the accompanying five-point proof.
- **Empty-cell cases.** Of the $16$ orientations for the canonical corner-empty configuration, $13$ fail by shared-vertex conflicts; the remaining three are eliminated by applying a common slack bound along the vertical and horizontal chains of adjacent two-point cells together with a cross-chain pair. Of the $16$ canonical edge-middle-empty orientations, $12$ fail by shared-vertex conflicts and $2$ by two-point chain bounds, leaving a mirror pair; in one branch, two points are pinned at $x = 5$ and join the four points already in $[0,5]$. In the center-empty case, $14$ orientations suffer vertex collisions, while the remaining two form a mirror pair of four-step cycles whose constraints reduce to two alternating cases pinning six points either into $x \in [0,5]$ or into $y \in [10,15]$. These three local proofs employ their own local point indexings; the explicit embeddings into the canonical indexing of the twelve points in the nine cells are recorded in the accompanying final reduction report.

Combining these pieces yields the closed six-point strip proposition without presupposing cell labels. We now show how **conditional uniqueness** follows once a six-point strip is established. Swapping axes if necessary, assume six points have $x$-coordinates in $[a, a+5+\delta]$, where $\delta = 1/6000$.

First, we establish a general estimate valid for any $0 \le \eta \le 1/100$. Order the six points inside a vertical strip of width $5+\eta$ by nondecreasing height. Since $(5+\eta)^2 + (3-2\eta)^2 \le 34$, consecutive vertical gaps are at least $3-2\eta$. Total height is at most $15$, so every vertical gap is at most $3+8\eta$, and summing the lower bounds from bottom and top shows that the $k$-th height ($k=0,\ldots,5$) differs from $3k$ by at most $10\eta$. Because $(3+8\eta)^2 + (5-6\eta)^2 \le 34$, consecutive horizontal steps are at least $5-6\eta$. Hence the six points alternate between the two sides of the strip, each lying within $7\eta$ of the corresponding reference line $x=a$ or $x=a+5$.

Apply this with $\eta = \delta$. Along each reference vertical line, three heights appear: one triple near $0, 6, 12$ and the other near $3, 9, 15$. Every remaining point among the other six lies within vertical distance at most $3 + 10\delta$ of some point in each triple. Since $(5-7\delta)^2 + (3+10\delta)^2 < 34$, every remaining point has horizontal distance at least $5-14\delta$ from both reference lines, and thus satisfies either $x \le a - 5 + 14\delta$ or $x \ge a + 10 - 14\delta$. Because the strip points span at least $5$ horizontally within $[0,15]$, wall bounds give $-\delta \le a \le 10$. If all six remaining points lie on the right, their own horizontal span gives $a \le 14\delta$; if all lie on the left, $a \ge 10 - 14\delta$; if both sides are occupied, wall bounds give $|a-5| \le 14\delta$. Substituting these bounds together with the $7\delta$ estimate for the six strip points shows that every point of the configuration satisfies $x \le 5 + 1/250$ or $x \ge 10 - 1/250$.

Divide each outer band by height into six rectangles of height $5/2$, assigning boundary points to one rectangle each. Even the closed rectangles have squared diagonal at most $(5 + 1/250)^2 + (5/2)^2 < 34$. Each therefore receives at most one point, and all twelve must receive exactly one. Applying the alternating estimate above on each band with $\eta = 1/250$ (measured from the right wall $x=15$ on the right band), note that if two points in the same height layer both lay on the inner sides of their bands, their squared distance would be at most $(5 + 14/250)^2 + (20/250)^2 < 34$. Therefore, the alternating patterns of the two bands lock into one another, and every coordinate differs from the corresponding coordinate of $Q$ or its reflection by at most $\max(7/250, 10/250) < 1/20$. Lemma 2 then yields exact coincidence.

Consequently, in the unit point-square $[0,1]^2$, the optimal minimum separation among the twelve points is $m = \sqrt{34}/15$: any configuration strictly beating $m$ still satisfies the closed lower bound after scaling to $[0,15]^2$, yet cannot be congruent to $Q$ because $Q$ contains pairs at equality. For $n=12$ congruent circles of radius $r$ in $[0,1]^2$, their centers lie in a square of side length $1-2r$. After rescaling this square to unit side, feasibility requires $2r/(1-2r) \le m$. The scaled copy of $Q$ attains equality, giving the optimal radius

$$r_* = \frac{\sqrt{34}}{2(15+\sqrt{34})}.$$

## 7. Historical Context and Contributions

Peikert, Würtz, Monagan, and de Groot [1] announced this family of optimal circle packings at the 1991 Zurich conference (published in 1992). In their survey [2, p. 36, Fig. 3], Würtz, Monagan, and Peikert noted that for $n=12$ the optimal packing has a rhombic pattern with minimum center-to-center distance approximately $0.388730$ in the normalized center-square, while Peikert [3, §6] records uniqueness and the exact value $m_{12} = \sqrt{34}/15$.

**Peikert's original computational record for $n=12$.** Peikert [3, p. 17] traces these optimality proofs to the 1991 work, noting that except for $n=17, 19$, the candidate packings had already been conjectured prior to the proofs. In [3, p. 19, Table 1], the $n=12$ entry reports a feasible lower bound of $0.3887301$, a coarse subdivision into $4 \times 4$ rectangles, and a finest mesh of $1024 \times 1024$; after symmetry reduction by occupancy codes, $267$ cases remained of which only $1$ survived elimination, taking $13$ CPU seconds for that phase. Table 2 of [3, p. 21] identifies the sole survivor as case no. $165$ (with a dash in the column for other hard-to-eliminate cases), with a resulting error-disk radius of $0.00005$ and a tested starting radius of $0.01$ for the uniqueness verification; the latter is not claimed to be a sharp threshold. Section 6 of [3, p. 24] states the uniqueness of the $n=12$ packing, and [3, p. 25] records $m_{12} = \sqrt{34}/15$. Because those figures refer to the **unit square of centers and Euclidean error disks**, whereas Lemma 2 uses side length $15$ and coordinatewise $\ell_\infty$ bounds, the numerical thresholds are not directly comparable.

**How the two proofs diverge.** The methodological summary of Peikert et al.'s route in the table below is drawn from the original authors' expositions [2, 3] (note that several illustrative figures there use $n=10$ or $14$ and cannot be transferred as runtime data for $n=12$).

| Aspect | Peikert et al.'s approach | Present twelve-point approach |
|---|---|---|
| Starting point | Obtain a numerical feasible lower bound close to the optimum, then rule out better configurations; finding candidates does not prove optimality. [2, p. 37, Step 1] | Anchor the exact threshold $34$ directly at the checkable configuration $Q$; prove six-point localization for **every** closed configuration meeting the threshold. |
| Combinatorial enumeration | Tile the center-square with diameter-controlled patches, enumerate choices of occupied patches modulo symmetry, and refine active subcells. [2, pp. 37–38, Step 2 and Figs. 4–5] | Fix the coarse $3\times 3$ grid allowing two points per cell; encode occupancies and double-cell orientations; reduce the nonempty case via shared vertices and $D_4$ symmetry to Table 1. |
| Boundary handling | Coarse rectangles and fine cells are closed; the authors explicitly allow one configuration to belong to multiple occupation codes. [3, pp. 19–20] | Initial banding uses half-open intervals for unique labels; proofs use only closed corner boxes, transport labels under reflections, and include equality on both branches of every split. |
| Region elimination | Start from all active subcells of one patch, discard a subcell of another patch if it is incompatible with every active subcell of the first; iterate, subdivide, and branch. [2, pp. 37–38, Figs. 5–7] | Use directed coordinate differences as unknowns; tighten bounds via triangle closure, sign-fixing from distance, secant cuts, and nonnegative rational combinations, returning explicit witnesses or contradictions. |
| Local neighborhood to equality | Start from error disks around candidate positions and trim by linear cuts; once all surviving regions contract inside $q<1$ scaled disks, iterate to uniqueness. [2, pp. 38–39, Figs. 8–9] | The paper uses the reflected contact chain to give $r \le 20r^2$, requiring a single entry into $r < 1/20$. Lean first extracts a width-$W$ strip via alternative certificates and tightens the **same** six points to width $5$. |
| Reader verification | [3, pp. 22–24] requires rational arithmetic to avoid rounding in linear cuts and proves scaling invariance; [2, p. 39] illustrates Maple polynomial checks for $n=10$. | The paper gives a deterministic integer recurrence; companion artifacts archive kernel-checked Lean tables, exhaustive classification, and axiom/import logs. The integer replay verifies Lemma 3; the Lean kernel checks a separate proof of the strip conclusion. |

Conversely, six-point strips also follow retroactively from the known optimality and uniqueness: after relabeling, any configuration attaining the distance threshold is an image of the rhombic configuration under a symmetry of the square, whose six points at $x \in \{0,5\}$ in $Q$ already form a strip. The present work provides an independent proof tailored to $n=12$ that deduces explicit six-point localization directly from coarse grid occupancies, cell orientations, and pairwise separation, and then recovers the optimal distance and uniqueness via conditional rigidity. Specific contributions include the oriented-pattern classification under closed boundary conditions, the seven-pattern rational propagation scheme, the explicit rigidity bound along fifteen reflected contact edges, and a Lean 4 formalization connected to the global theorem. Symmetry reduction, region elimination, and local contraction already appear in the original literature; our finite rational recurrence operates with fixed branches and round counts on these seven orientations, and its counts describe this proof rather than a complexity comparison with the earlier method. Although the companion repository also preserves an earlier proof built on $250$ certificate trees, the dependency chain of the present formalization is entirely independent of those trees.

## Appendix: Correspondence Between Paper Computations and Lean Certificates

**Paper computation.** Lemma 3 sets $H = 1000$, reduces `A3` and `A4` by comparing $h$ and $v$, and splits `B1` at $x_6 = 8$. All eight endpoints of the rational recurrence are re-verified by the accompanying Python checker: surviving branches first establish coordinatewise error bounds $R/H$ and then invoke Lemma 2 to pin down exact coordinates. The round counts and $R$ values in Lemma 3 belong to this route.

**Lean certificates.** The Lean formalization directly verifies the slack arguments for `A1` and `A2`, the local geometry of `B2` and `B3`, and the opposite-side squeezing for the eighth representative. For `A3`, `A4`, and `B1`, the kernel checks alternative certificates establishing the same nonempty-cell strip theorem: `A3` splits at $x_4 \le 3/2$ or $x_4 \ge 3/2$, `A4` splits at $x_1 \le 7$ or $x_1 \ge 7$, and `B1` uses a single branch. In order across the two branches of `A3`, the two branches of `A4`, and `B1`, the five tables at scale $120{,}000$ run for $7, 7, 7, 6, 15$ rounds and produce upper bounds for the six selected scaled coordinates, with respective maxima $600{,}001$, $600{,}005$, $600{,}001$, $600{,}008$, and $600{,}001$—all strictly below $120{,}000W = 600{,}020$. The corresponding axis and index set, in the same order, are $(x,S),(y,U),(x,S),(y,V),(x,S)$. This first secures a strip of width $W$, after which conditional uniqueness pins all points to integer coordinates and tightens the very same six-point subset to width $5$. These splits and bounds correspond to Lean's own certificates, whereas the recurrence of Lemma 3 and the subsquare computation for the eighth representative are checked by the standalone verifier.

### A.1. From paper claims to checked declarations

In the tables, `T` expands to `PackingResearch.Twelve`, `G` to `PackingResearch.Twelve.BottomGrid`, and `S` to `PackingResearch.Twelve.StripResearch`. These are abbreviations for namespace prefixes, not Lean aliases. Lean files listed by basename are in the directory `PackingResearch/`. Each declaration names the result actually checked.

| Paper claim | Declaration or verifier | Verification and source |
|---|---|---|
| A1, A2: impossible | `G.sevenA1_impossible`; `G.sevenA2_impossible` | Lean: common slack argument of Section 5; `TwelveSevenA12.lean`. |
| A3: named six points | `G.sevenA3_bands` | Lean: two certificates split at $x_4=3/2$; `TwelveSeven.lean`. |
| A4: named six points | `G.sevenA4_bands` | Lean: two certificates split at $x_1=7$; `TwelveSeven.lean`. |
| B1: named six points | `G.sevenB1_band` | Lean: one certificate, no split at $x_6=8$; `TwelveSeven.lean`. |
| B2: impossible; B3: upper strip | `G.sevenB2_impossible`; `G.sevenB3_band` | Lean: geometric exclusion and direct strip localization, respectively; `TwelveSevenB23.lean`. |
| Eighth representative: impossible | `S.no_empty_cs5_impossible`; `G.SevenSymmetry.eighth` | Lean: four-point obstruction and its label map; `TwelveStripHand.lean` and `SevenBatchGeometry.lean`. Python separately replays the 100 subsquares of Section 2. |
| Lemma 3: eight stopping values | `solve` and `EXPECTED` in `verify/verify_n12_seven.py` | Python: exact integer replay at $H=1000$. No Lean declaration is claimed for this recurrence. |

The five Lean data files are `TwelveSevenA3LBounds.lean`, `TwelveSevenA3RBounds.lean`, `TwelveSevenA4LBounds.lean`, `TwelveSevenA4RBounds.lean` and `TwelveSevenB1Bounds.lean`; their common checking rules are proved in `TwelveSevenBounds.lean`. The equality witnesses are built separately from the final assembly. Import `PackingResearch.TwelveSevenWitnesses` for `G.SevenWitness.a3_attains`, `a4_attains`, `b1_attains` and `b3_attains` (all four in that namespace) in `TwelveSevenWitnesses.lean`.

### A.2. Dependencies of the global result in Section 6

| Result used in the paper | Lean declaration | Source file |
|---|---|---|
| Nine-point rectangle; L-shaped obstruction | `T.nine_in_15x10_has_six_in_half`; `T.no_L_triple_2x2` | `TwelveFiveHand.lean` |
| All 195 bottom-row representatives | `G.all_bottom_grid_representatives_force_strip` | `TwelveFiveHandBottomCases.lean` |
| Exhaustive bottom-row coverage | `G.admissible_bottom_grids_force_strip` | `TwelveFiveHandBottomCoverage.lean` |
| Five points in a grid row or column | `T.five_grid_lines_force_strip` | `TwelveFiveHandReduction.lean` |
| Reduction to four points in every row and column | `G.four_grid_reduction` | `TwelveFiveHandReduction.lean` |
| Empty-cell occupancy and oriented codes | `G.EmptyGrid.population_of_empty`; `G.EmptyGrid.oriented_of_empty` | `TwelveEmptyPopulation.lean`; `TwelveEmptyClassification.lean` |
| All empty-cell orientations | `G.empty_four_force_strip` | `TwelveEmptyFour.lean` |
| All 48 nonempty codes: width $W$ and width $5$ | `G.nonempty_four_force_strip`; `G.nonempty_four_force_five` | `TwelveSevenNonempty.lean` |
| Local rigidity; uniqueness given a strip | `T.local_unique`; `T.one_strip_unique` | `Twelve.lean`; `TwelveLocalization.lean` |
| Unconditional closed strip of width at most $W$ | `S.closed_strip_claim_hand` | `TwelveStripFinal.lean` |
| Optimal radius; uniqueness up to symmetry and relabeling | `S.twelve_optimal_from_hand`; `S.twelve_unique_from_hand` | `TwelveStripFinal.lean` |

For the three canonical empty-cell positions, `G.EmptyGrid.corner_empty_adapter` excludes the corner, `G.EmptyGrid.edge_empty_adapter` gives a vertical strip, and `G.EmptyGrid.center_empty_adapter` gives a strip on one axis. All three are in `TwelveEmptyAdapters.lean`. The final assembly first obtains a strip, then uses conditional rigidity to deduce uniqueness. The earlier 250-tree global uniqueness proof is not a premise.

### A.3. Pinned repository and reproduction

The companion Git repository is distributed with this paper as the self-contained file `N12-proof.bundle`. Its clone address is `./N12-proof.bundle` relative to the directory containing the supplied bundle. The commands below pin the proof snapshot itself, including the certificate data and audit scripts; no hosted repository is required.

```text
git clone ./N12-proof.bundle N12-proof
cd N12-proof
git checkout --detach 4d26a62621eda29b651a399cba445e719aad9f79
python verify_all.py
```

Use Python 3.10 or later, Git, and elan with Lake on the executable path. The toolchain is Lean **4.24.0** (`lean-toolchain`). Mathlib is **v4.24.0**, commit `f897ebcf72cd16f89ab4577d0c826cd14afaafc7`; `lake-manifest.json` pins all nine dependency revisions. First-time toolchain and dependency downloads need network access. To use the matching precompiled mathlib cache, run `lake exe cache get` from the clone before verification.

The last command first replays the Section 4 recurrence, then checks the 195 bottom-row representatives (247 leaves, 18,894 rows), then runs the eight Lean acceptance commands. The two arithmetic replays use only the Python standard library and can be run separately. The Lean stage builds the final module, compiles it independently, checks the axiom reports, and records actual project imports in `evidence/n12_strip_final/result.json` and the adjacent audit logs. Its success certifies the Lean declarations above, not the stopping values of the paper recurrence.

## References

1. R. Peikert, D. Würtz, M. Monagan, and C. de Groot, “Packing circles in a square: A review and new results,” in P. Kall (ed.), *System Modelling and Optimization*, Lecture Notes in Control and Information Sciences 180, Springer, 1992, pp. 45–54. [DOI: 10.1007/BFb0113271](https://doi.org/10.1007/BFb0113271).
2. D. Würtz, M. Monagan, and R. Peikert, “The History of Packing Circles in a Square,” *Maple in Mathematics and the Sciences*, MapleTech Special Issue, 1994, pp. 35–42. [Authors' scanned copy](https://www.cecm.sfu.ca/personal/monaganm/papers/CirclePacking.pdf) (page numbers refer to the original printed pagination).
3. R. Peikert, “Dichteste Packungen von gleichen Kreisen in einem Quadrat,” *Elemente der Mathematik* **49** (1994), no. 1, pp. 16–26. [ETH Library original issue](https://doi.org/10.5169/seals-45416); see in particular §§3–5, Tables 1–2, and §6.
