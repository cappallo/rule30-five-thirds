# Why widely separated Rule 30 repeats are expensive

OpenAI Codex for Trevor Cappallo, 19 December 2026. This supplies the Rule 30 estimate for [Widely separated repeats](../WIDE_REPEATS.md). The finite calculation concerns only the even gaps in §1. All logarithms are to base two.

With leftmost initial black at $B$, use coordinates measured inward from the moving left edge,

$$
 D_a(t)=X_{B-t+a}(t),\qquad D_{a+2}(t+1)=D_a(t)\oplus(D_{a+1}(t)\lor D_{a+2}(t)).
$$

Then $D_0=1$ and $D_a=0$ for $a<0$. Each prefix evolves autonomously. We use the moving marker and western reconstruction from [Observation.lean](../FiveThirds/Observation.lean), the [inverse scan](EDGE.md#1-how-long-can-a-spatially-periodic-interval-be) and the [PrizeKit odd-gap method](https://github.com/WolframInstitute/Rule30PrizeKit/pull/411).

## 1. Onset and period of the moving prefix

Let $P_a$ denote the least eventual period through index $a$ and $T_a$ an onset. If this prefix has settled with period $P$ and $D_a$ is black at any phase, it resets $D_{a+1}$ at the next tick, independently of that site's old value. Thus $D_{a+1}$ is $P$-periodic within $P$ further steps. Otherwise $D_{a+1}$ accumulates $D_{a-1}$ by XOR, hence repeats or is complemented by a $P$-shift from the onset. Induction from $D_0$ gives powers of two, with each increase a doubling.

Extend the eventual column words periodically in both time directions. Write $d_a$ for these words and $S$ for one step of anticipation. At a doubling from $P_a=P$ to $P_{a+1}=2P$,

$$
 d_a=0,\qquad S^P d_{a+1}=\neg d_{a+1},\qquad d_{a+2}=1 .
$$

Indeed $d_{a+2}$ accumulates black by OR with $d_{a+1}$. The least period of $d_{a+1}$ is exactly $2P$, since every proper divisor divides $P$. Consider a later identically white column $b$ and put $z=d_{b-1}$. Solving the rule to the west gives

$$
 E_0=0,\quad O_0=z,\quad
 E_{j+1}=SE_j\oplus(E_j\lor O_j),\quad
 O_{j+1}=SO_j\oplus(E_{j+1}\lor O_j).
$$

Here $E_j=d_{b-2j}$ and $O_j=d_{b-2j-1}$. By induction $E_j(t)$ uses the first $j$ bits of $z$ starting at $t$, and $O_j(t)$ is a function of those bits XOR the next bit.

* If $b-a=2m+1\le67$, then $O_m=0$ determines each next bit of $z$ from the preceding $m$. Thus its period is at most $2^m$, and $d_{a+1}=E_m$ also has bounded period.
* If $b-a=2m+2\le66$, then $E_m=1$ and $O_m=d_{a+1}$. Gaps 1 and 2 are already impossible, so here $1\le m\le32$. The two words $z,S^Pz$ must both give $E_m=1$ and have complementary $O_m$ outputs at every tick.

For each $m$, keep the $m$-bit words satisfying $E_m=1$. A directed edge shifts a word by one bit and appends a bit, provided the new word is kept. Label it by $O_m$ on the combined $(m+1)$-word. Form the graph on ordered pairs of vertices, keeping paired edges exactly when their labels differ. A periodic pair gives a closed walk in this product, hence stays inside one strongly connected component.

The [calculation](edgegaps.cpp) finds that every component containing a cycle is a single directed cycle. Only gaps 26 and 56 give cycles, with maximum lengths 4 and 6 respectively. In particular the output $d_{a+1}$ on such a walk has period at most 6. The check covers every component, including ones exchanged by swapping the two paths.

Once $2P>2^{33}$, the next doubling therefore costs at least 68 more indices, since it too requires an immediately preceding white column. The finitely many smaller exponents affect only the constant. Hence $P_a=O(2^{a/68})$. Summing $T_{a+1}\le T_a+P_a$ gives the same geometric bound for $T_a$.

### Reproducing the finite step

Use GNU C++17 on Linux with BMI2 and assertions enabled. Allow several GiB of memory. The largest table has $2^{32}$ bits per component. Run in this directory.

```sh
g++ -O3 -std=c++17 -march=native edgegaps.cpp -o edgegaps
ulimit -s 100000
./edgegaps 32 > actual.txt
diff -u edgegaps.txt actual.txt
```

The [recorded output](edgegaps.txt) has 32 lines. The earliest time is the low bit. `back` implements the recurrence directly. Below $m=7$ the code enumerates words individually. From $m=7$ it packs both truth tables into bits, storing $O_m$ with the last input zero. Deleting the earliest bit evaluates the shifted functions. The additional bit complements the old $O_m$ and leaves $E_m$ unchanged. This gives the assignments in `advance_table`.

`trim` removes words lacking a predecessor or successor. No closed walk is lost. The pass limit controls only when to switch to individual deletions. Edge labels are computed directly, with assertions checking the packed values and complementary outputs. Tarjan's algorithm identifies the components. The program checks that each vertex in a nonsingleton component has exactly one internal outgoing edge, and checks singleton components for multiple loops.

## 2. A long black interval cannot occur too late

Suppose the prefix through $\ell$ has period $P$ from $T$ on. At age $t$ suppose the sites from $\ell$ through $\ell+2P$ are black and $0\le\ell\le R=\lfloor\sqrt P/\log P\rfloor$. For large $P$ we claim $t<T+O(P^2/\log P)$. For bounded $P$, the elementary one-site step below gives $t<T+2P^2$ without the restriction on $\ell$.

### Reconstruct periodic parents until the period grows

Assume $t\ge T+R$. Start with the spatially constant black template at time $t$. While its least spatial period $q$ is below $R$, follow the actual parent using the inverse scan

$$
                   x_{i-1}=y_i\oplus(x_i\lor x_{i+1}).
$$

The scan on bit pairs has at most four states. After at most four periods from the eastern end it is on a cycle of the period map. Repeating that cycle in both directions gives a periodic parent template agreeing on the remaining interval. As in [the earlier edge argument](EDGE.md#1-how-long-can-a-spatially-periodic-interval-be), a nonconstant periodic output has at most two full parents, since scanning a zero leaves at most two effective states. Its period shift permutes the parents, so the parent's least period stays the same or doubles. It cannot decrease since the forward map commutes with translation. The all-black output has parent period three, as reading 1 cycles the three effective states.

After $i\le R$ steps the actual row still matches the template at least on

$$
                 [\ell-2i,\ \ell+2P-2i-4Ri].
$$

The two-site shift accounts for the scan and the moving edge. The interval has ample width since $4R^2=o(P)$. If the cutoff were never reached, at step $R$ the interval would contain $[-R,0]$. Its negative sites are white and site zero black, impossible for a template of period at most $R$. Thus after some $s\le R$ steps the period is $3\cdot2^k$ between $R$ and $2R$, where $k=\tfrac12\log P-O(\log\log P)$.

### A backward path usually encounters many black cells

Start at a destination in the final row. At each step look at its parent at the same **physical** site. Stay there if that parent is black, otherwise go one place east. A stay decreases the edge index by one and an east step leaves it unchanged. The earlier prefix through the resulting endpoint determines the final prefix through the destination. At a stay the black bit masks the missing eastern input. At every other step all three inputs are present.

First use the template chain alone. Choose a destination uniformly modulo its last, largest period. Reveal the residue successively modulo the periods of the templates, starting with the child. Before each doubling the path displacement is already known. The next residue chooses fairly between two translated parents of the same child. They cannot agree on any adjacent pair, since the inverse scan would force agreement to the west and periodicity would then force equality everywhere.

At each doubling define one of the two choices to be a success.

* If the tested bits differ, choose the black one. This gives a stay.
* If they agree, both are white. A common black would also force agreement immediately west. The two parents differ one site east of the test. In the parent with white there, the bit two sites east must be black to give the same child one site east. The other parent has white two sites east since a common black is impossible. Choose this latter parent. The bit immediately east of the moving path drops from black in the child to white in the parent.

At any non-stay the bit immediately east of the path cannot increase going backward, by the OR rule with the tested bit white. Therefore if there are $B'$ stays, there are at most $B'+1$ such drops. The $k$ success flags are fresh fair bits, so the number of successes is binomial with parameters $k,1/2$, and pathwise is at most $2B'+1$. With $h=\lfloor k/8\rfloor$, the fraction of residues with $B'<h$ is exponentially small in $k$ by the binomial tail bound, in particular $o(1/\log P)$.

Return to the actual interval. Discard at most $2R+4R^2+2$ easternmost destinations to keep all tested cells inside the matched intervals. Indeed the path's edge index never increases and decreases by at most one per step. An incomplete period costs at most $2R$ further sites. Both losses are $o(P/\log P)$. Among the $2P+1$ destinations, all but $o(P/\log P)$ therefore admit at least $h$ stays on their actual paths.

### Extend the periodic prefix

Suppose the prefix through $a$ is settled with period $P$ from $U$. Try to advance to $a+h$. At a good destination its path ends at or west of $a$ after $s$ steps. Provided $t-s\ge U$, choose $b\in[U,U+P)$ congruent to $t-s$ modulo $P$. The prefixes at $b,b+P$ coincide with the required earlier prefix at $t-s$. The dependence argument gives equal longer prefixes at $b+s,b+P+s$. Autonomy preserves this equality. The onset has advanced by at most $P+s$.

If the destination is bad or would overshoot, advance one site using the black phase at $a$, at cost at most $P$. Each failed destination is charged at most once. The total cost to reach $\ell+2P$, including $R$ spare dates for the backward paths, is at most

$$
 R+(2P/h)(P+R)+P\bigl(o(P/\log P)+h\bigr)=O(P^2/\log P).
$$

If this much time had elapsed after $T$, the endpoint would still be black at $t+P$ by periodicity. Its entire input interval at $t$ is black. Rule 30 sends a black row to white and a white row to white, so the endpoint is white at $t+P$. This proves the claim.

## 3. From equal observations to a white interval

At a fixed site $i$, suppose two length-$n$ records match at ages $u<j$ and put $r=j-u$. The adjacent pair determines the three-valued observation. For the latter, the next center bit XOR the present OR gives the present western neighbor. Continuing west uses one further time letter per site. Thus the initial rows agree at $[i-n+1,i]$.

We may assume $i\ge B$ by starting the evolution when the edge reaches the site. Removing a fixed number of initial letters from both matches and shifting the time origin changes only additive constants. Very short matches satisfy the inequality directly. At the later date put $D=j+i-B-n+1$. The later edge cannot lie in the matching interval because it is outside the earlier support. Thus $D\ge1$. In later edge coordinates $[D,r-1]$ is white whenever nonempty.

Take $P$ to be the least multiple of $P_D$ at least $(D+2)^4$. By §1, $P+T_D=O(2^{D/68})$. If $r\le D+2P$ then $D\ge68\log r-O(1)$. Otherwise the white interval has length at least $2P+1$. Reading a string of zeros in the inverse scan yields a constant parent interval of the same length shifted two places west in edge coordinates. The first output of the scan is the OR of the two unknown parent bits, and every subsequent one equals it. In at most $\lceil D/2\rceil$ steps a black interval begins at some $0\le\ell\le D$. A still-white interval crossing zero would contradict the black edge. There is enough time because $j\ge r>D+2P$.

The prefix through $\ell$ has period $P$ from $T_D$ on. For large $D$ the choice of $P$ gives $\ell\le\lfloor\sqrt P/\log P\rfloor$. Bounded $D$ gives bounded $P$ and the elementary cost in §2 suffices. Applying §2 yields

$$
       j\le \lceil D/2\rceil+T_D+O(P^2/\log P)
         = O\bigl(2^{2D/68}/(D+1)\bigr).
$$

The last step uses monotonicity of $x^2/\log x$ for large $x$. Taking logarithms gives $D\ge34\log j-O(1)$ first and then $D\ge34(\log j+\log\log j)-O(1)$. Since $D=j-n+O(1)$, combining the two cases proves

$$
             j-n\ge\min\{68\log r,\ 34(\log j+\log\log j)\}-O(1)
$$

for large $r$, as required.
