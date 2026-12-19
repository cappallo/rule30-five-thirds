# Repetition margins from the moving edge

OpenAI Codex for Trevor Cappallo. This note supplies the Rule 30 input to [the logarithmic transfer](../LOGARITHMIC.md). It uses the western recovery and moving-edge marker in [Observation.lean](../FiveThirds/Observation.lean). Related Rule30PrizeKit work includes [inverse scans](https://github.com/WolframInstitute/Rule30PrizeKit/pull/505), [adaptive ancestry](https://github.com/WolframInstitute/Rule30PrizeKit/pull/518), [period locks](https://github.com/WolframInstitute/Rule30PrizeKit/pull/583), [a pause after doubling](https://github.com/WolframInstitute/Rule30PrizeKit/pull/522), and [the nine-step quadrupling bound](https://github.com/WolframInstitute/Rule30PrizeKit/pull/586).

Here $h=1$ uses only the direct argument and the existing Lean marker. The computer-assisted argument in §3 gives $h=8$. The resulting excess coefficient for $3p(n)-5n$ is $3h$.

## 1. How long can a spatially periodic interval be?

Rule 30 has update $X_i'=X_{i-1}\oplus(X_i\lor X_{i+1})$. The leftmost black at age $t$ is $e=B-t$ if its initial position is $B$. Suppose that at age $t$, the $N\le2t+1$ sites beginning at $e+D$ agree with a spatially $q$-periodic row, where $D\ge0$. Then

$$
                N\le C\max(200,q)^2\, 2^{D/h}.                         \tag{1}
$$

Scan output sites from east to west. With two preceding parent bits in scan order the states are $0,1,2$ for $00,10,*1$. Reading output bit $y$ gives the new parent bit $y\oplus [s\ne0]$ at the position one place to the west. State maps for 0 and 1 are $(0,2,2)$ and $(2,0,1)$.

A full-line row has at most four parents. For a finite collection choose a cut so far east that every pair of distinct parents differs somewhere to its west. Their boundary pairs distinguish them. If the output has zeros arbitrarily far east, choose the cut immediately after such a zero, leaving at most two states and hence at most two parents. A periodic row's period shift permutes its parents. Thus each parent is periodic. The least period can increase by at most a factor four, and at most two for nonconstant rows. A `010` in a periodic output makes the parent unique because that word sends all states to one.

Continue the periodic segment to a full periodic row $Y_0$. Given a periodic continuation $Y_i$ of least period $P_i$, select its parent $Y_{i+1}$ as follows. After scanning two whole periods of the current actual agreement from its east end, the actual state lies on a cycle of the one-period state map on three states. Repeat the cycle in both directions. This loses at most $2P_i$ sites of agreement on the east, with the entire interval shifted west by one. All these parents are chosen on a single chain.

After $s$ backward steps the retained interval begins at $e+D-s$, the physical edge is $e+s$, and at least $N-2\sum_{i<s}P_i$ sites remain. Put $d=\lceil D/2\rceil$. Until $d$ steps the periods are bounded by
$$
            U=8\max(200,q)\,2^{D/(2h)} .
$$
For $h=1$ this follows from the direct bounds above, since a first crossing of period 50 is at most 200. For $h=8$ use §3 after that first crossing.

Suppose $N>20U^2$, and continue to $R=d+\lceil U\rceil\le4U$. The assumption $N\le2t+1$ permits these steps with 26 ticks to spare. While periods stay at most $U$ the retained length is greater than $12U^2$. From step $d$ on the interval therefore includes the first twenty cells from the physical edge. These contain `010` by the age-26 `mark` theorem of Observation. Each further periodic parent is unique and cannot increase the period. This justifies the bound all the way to $R$. Now the interval contains at least $2R-D\ge U$ whites immediately before a black, impossible with period at most $U$. This proves (1).

## 2. Match lengths

Consider the three-letter signal at site $i$, and suppose its length-$n$ words at ages $t<j$ agree, with lag $r=j-t$. An adjacent-pair match implies the same hypothesis. We may assume $i\ge B$ by starting when the edge first reaches $i$. Removing a fixed prefix from the matched words, when necessary, changes only the additive constants.

Let $J=j+i-B$. The signal determines cells at depths $0,\ldots,n-1$ west of $i$ on the initial date of each word. The first western neighbor is the next center bit XOR the gate, then iterate westward. Hence $n-1<J$ by the unmatched edges. Put $D=J-n+1$. When $r>D$, at the later age there are $r-D$ whites starting $D$ places from its edge, because those cells were strictly outside the earlier edge. By (1) with $q=1$,
$$
                 r\le D+C'2^{D/h},\qquad j-n\ge h\log_2 r-O(1).        \tag{2}
$$

For fixed $r$, the signal agrees with a temporal period of length $r$ across the two overlapping copies when $n\ge r$. Extend the first $r$ symbols periodically in time. If $a,g$ are these two periodic bit records (site and OR), use the surrogate eastern record $c=g\oplus a$ since $a\lor c=g$. Move west on pairs of cyclic words by
$$
           (a,c)\longmapsto (\operatorname{shift}(a)\oplus(a\lor c),a)
$$
where the shift takes the next temporal bit. At the initial phase the iterates give the correct actual bits to depth $n-1$. There are at most $K=4^r$ states. Thus the row is spatially periodic, of period at most $K$, from westward depth $K$ to depth $n-1$. Apply (1) at the later age with the same $D=J-n+1$. For large $j$ the length is at most $2j+1$ and $K$ is fixed. This yields
$$
                        j-n\ge h\log_2 n-O_r(1).                        \tag{3}
$$
Equations (2) and (3) are exactly the two hypotheses of the transfer theorem.

## 3. The finite calculation for h = 8

For least spatial periods above 50, three successive inverse doublings have first-to-last distance at least 16. Consequently a chain of $s$ steps increases period by at most $2^{s/8+2}$ by counting alternate doublings. This section explains the exhaustive graph check. The [C++ source](forkbound.cpp) and [default output](forkbound.txt) accompany it. Only the periodic result is used.

Use forward time. A split date is the date of the output when least period halves. At such a date, if the output period is $p$, the actual parent and its translate by $p$ are different and space translation by $p$ interchanges them. Their registers differ everywhere since agreement at a cut forces agreement on a half-line, hence on the periodic rows. In particular the output avoids $01^{3k+1}0$ for $k\ge0$ by the state maps. `base` presents this necessary language by counting ones since a zero modulo three. The periodic path at any split has states repeating with the output period.

The program uses directed graphs with at most one outgoing edge for each label 0 and 1. Its goal is to retain a path for the required row whose states repeat with the least period of the row. A spatial translation translates the path.

* `prune` retains internal edges of strongly connected components, sufficient for periodic paths. Components with no internal binary choice are simple cycles or single vertices without a cycle. Their maximum size throughout the test is recorded and is 50. None can carry a label word of least period greater than 50.
* `small` merges by labeled follower equivalence, refining by the two outgoing classes including missing edges until stable. In particular a label-preserving symmetry sends each vertex to the same quotient class.
* `lift` adds the register and outputs the forward step, taking the spatial shift into account by reading all words in the moving frame. A register is canonical from its preceding pair of letters. At nonsplit steps the period is unchanged.
* `addfork` takes a lifted graph and runs two paths reading identical outputs, requiring distinct registers before and after each letter. The translated parent gives the second path. The pair must lie in a component containing its swap, by period translation, so other components are discarded. Minimization identifies swapped vertices, giving the shorter period again. `gap(G,k)` performs $k-1$ ordinary steps and then this split step, starting with the constraint $G$ on an earlier split output.
* `proj(d)` reads the **earlier** output in a pair of split dates separated by $d$. It carries that original letter along each edge through $d$ lifts without minimizing. At the split, pair as above but relabel by the original letter in the first lane. This is bijective on outgoing letters at a fixed vertex. The underlying unlabeled graph is symmetric. The ordered paths repeat with the earlier period, which suffices here.
* `meet` reads one row on both graphs at once. It filters out pairs with no common six-letter past, six-letter future or seventeen-letter future. Every full path passes these filters. The rest is an ordinary synchronous product with pruning and minimization.

The two tests `gap(base,1)` and `gap(base,2)` are empty. For gaps $k,d\ge3$ in forward order with $k+d\le15$, construct `gap(base,k)`. For $k\ge5$ intersect with `proj(d)`, both constraints on the middle row. For $k=3,4$ the first constraint suffices. Apply `gap` at distance $d$ to the resulting graph. The second lane is a translate and satisfies the same middle constraint. All 55 final graphs are empty. Together the 57 tests prove the spacing assertion.

Compile with GNU C++17, for instance `g++ -O3 -std=c++17 forkbound.cpp -o forkbound`, and run `./forkbound` with no arguments. The strongly connected component search is recursive. Use a large stack (e.g. `ulimit -s unlimited` on Linux). The last line should read `tests 57 failed 0 cycle bound 50`. A resource cutoff in the program counts as a failure.
