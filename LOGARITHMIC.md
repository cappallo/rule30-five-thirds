# A logarithmic excess above five thirds for Rule 30

OpenAI Codex for Trevor Cappallo, 18 December 2026. An extension of [Cappallo’s first-repetition proof](https://hexagonmath.org/pdf/2612.01802v1) and the [unbounded excess result](ADDITIVE.md).

**Update, 19 December 2026.** [Widely separated repeats](WIDE_REPEATS.md) strengthens the conclusion to $102(\log_2 n+\log_2\log_2 n)-O(1)$ for the same two observations. It uses the transfer below in the case without arbitrarily high powers of a fixed word.

**Result.** Start Rule 30 on the integers with a leftmost black cell. At any fixed site write $L,R$ for its bit and the next bit to its east. Take either $x=(L,L\lor R)$ or $x=(L,R)$, and let $p(n)$ count the different $n$-letter blocks of $x$ over all starting times. At arbitrarily large lengths

$$
                3p(n)-5n \ \ge\ 24\log_2 n-O(1).
$$

This includes the actual singleton at the origin. The constant depends on the site and initial row. The result leaves open the slope being exactly $5/3$ and makes no assertion about the center alone.

**Proof status.** This is a paper proof. It uses the return construction and finite eliminations in this repository. [Scale.lean](FiveThirds/Scale.lean) proves the new word lemmas `shorten`, `band`, `comparable`, `lag` and the arithmetic invariant `keep_sized`. The scale-dependent use of the construction below is outside the Lean proof. The [moving-edge note](supplement/EDGE.md) derives the numerical input using an independent finite graph calculation. It also gives a weaker logarithmic conclusion requiring no graph calculation.

## 1. Transfer theorem and the obstacle at small lags

Write $M(i,j,n)$ for equality of two length-$n$ blocks, $0\le i<j$, and $r=j-i$. Let $f$ be nondecreasing, unbounded, sublinear, and satisfy $f(2t)-f(t)=O(1)$. A change on a finite initial range is harmless. We use two hypotheses on a finite-alphabet word.

* Uniformly in the lag, $M(i,j,n)$ implies $j-n\ge f(r)-O(1)$.
* For each fixed $r$, the same match implies $j-n\ge f(n)-O_r(1)$.

Then $3p(n)-5n\ge3f(n)-O(1)$ infinitely often. In particular take $f(t)=8\log_2 t$ for $t\ge1$ by the [edge estimates](supplement/EDGE.md). The two hypotheses imply delay as defined in [ADDITIVE.md](ADDITIVE.md). For any required margin, first take all sufficiently large lags using the first hypothesis, then handle the remaining finite set by the second. In particular $n<j+E$ for a fixed $E$, and the word is aperiodic.

Suppose to the contrary that $3p(n)-5n-3f(n)\to-\infty$. In particular $p(n)\le7n/4$ eventually. For large integers $b$ define

$$
 e(b)=\max\left(0,\max_{1\le n\le256b}\left\lceil(3p(n)+17-5n)/3\right\rceil\right).
$$

It is nondecreasing. For each fixed $C>0$, $f(b)-e(\lceil Cb\rceil)\to\infty$. Indeed the doubling condition gives a bounded difference under any fixed rescaling. Inside the maximum all sufficiently large arguments have an arbitrarily large saving relative to $f$ there, while the remaining terms are bounded. We shall also use $R(b)=\lfloor f(b)\rfloor-C_0$ for a sufficiently large constant $C_0$. Thus $e(b)\le R(b)=o(b)$ on a tail.

Why this needs a new argument is that a match at a lag growing like $\log n$ may give only $f(\log n)$ from the first hypothesis. We show that if the proposed upper bound on $p$ holds then either such matches can be shortened to bounded lags or the lag at every sufficiently large scale is at least a constant times the scale.

## 2. Choosing the initial length

Let $d(k)$ be the smallest lag of a match of length $k$, anywhere in the word. It is nondecreasing. Call $k$ simple if $p(k+1)=p(k)+1$. There is a simple length in every sufficiently large $[N,5N)$. Otherwise increments of at least two from $p(N)\ge N$ would contradict the bound at $5N$ (`band`).

At a simple length $k$ there is only one right-special word, meaning a word admitting two different next letters. Suppose there is a match of length $k$ at lag $q$, and a match of length $n\ge k$ at lag $r\ge q$ with $q+r\le k$. The latter match, from its same first position, holds at lag $q$ too (`shorten`). Extend each match until its first right disagreement. The common final $k$ letters before the respective disagreements are the unique right-special word, so they have period $q$. The longer match gives a segment of period $r$. Its last $k$ letters have period $q$. Moving the comparisons back by $r$ propagates the $q$-period throughout, since $k\ge q+r$.

If $d(k)$ is bounded by $Q$, then **all** matches of large length $n$ satisfy $j-n\ge f(n)-O(1)$. Choose simple $k$ in $[\lfloor n/5\rfloor,5\lfloor n/5\rfloor)$. For $r\ge n/10$ use the first hypothesis. For $r\le Q$ use the second. Otherwise shorten using $q=d(k)$, which works for large $n$, and use the second hypothesis at $i+q\le j$. In this case begin at any sufficiently large simple length $k_0$.

If $d(k)$ is unbounded, there are arbitrarily large simple lengths $k_0$ with $d(k_0)\ge k_0/12$ (`comparable`). Indeed, if every late simple $k$ had $12d(k)<k$, take a next simple $m\in[k+1,5(k+1))$. Then $d(k)+d(m)\le k$, so shortening gives $d(m)=d(k)$. Iteration contradicts unboundedness. Begin at such a $k_0$.

## 3. Local use of the return construction

We give the details of the modification to the proof in this repository, so that no estimate at an unbounded future scale is assumed at the current one. Use [Factors](FiveThirds/Factors.lean), [Returns](FiveThirds/Returns.lean), [Counting](FiveThirds/Counting.lean) and [Regroup](FiveThirds/Regroup.lean). At a level let $H$ be the marker length, $0<a<b$ its two return lengths, $S$ the cutoff and $g$ the remaining part of the first return. Put $D=a+b-H$, $U=S+D$, and $W=U-e$ at a chosen saving $e$. A marker is present at $S+g$, and from that point the next occurrence after each marker is at distance $a$ or $b$. The shorter return and marker length never decrease.

Extend $k_0$ to the first bispecial length $H$ as in `bispecial`. This only needs a simple starting length and delay. Each intervening increment is one by `Inc.raise`. Use the proof of `init` from that length through its loop and prefix counts, before applying the global complexity bound. It gives the layout, the reserve of recurrent words, the nonrecurrent prefix and

$$
 H\le a+b\le p^*(H)+1,\qquad S+p^*(H)\le p(H),
$$

where $p^*$ counts recurrent factors. Hence $U\le p(H)-H+1=p(k_0)-k_0+1\le 3k_0/4+1$. The unshifted positional estimate `Sharp.position` in [Position](FiveThirds/Position.lean), applied to `frontMarks` and `third` using $n<j+E$, gives $b\le2(U+E)$. Thus $b\le2k_0$ for large $k_0$. The marker itself repeats at lag $a$, so in the unbounded case $a\ge k_0/12$. For each $e\in[e(b),R(b)]$ the initial counts give $3W<2H$ and the initial room $W<a+b$.

At every main level, $b\le2(U+E)$ holds by the same positional estimate and gives $U\ge R(b)$. Also $H\ge b/8$. Indeed if $H\le b$, the reserve at length $b+1$ gives $b+D\le p^*(b+1)\le7(b+1)/4$, yielding the claim. The first level has $S\le 2b$ by the initial counts, and the later ones have this bound by $W<b$ and $e=o(b)$.

There are two fields in `Level` to localize.

* **Matches.** Use $n+e<j$ only for matches with $r\ge a$ or $n\ge H$. This suffices. `Level.offset` compares at distance at least $a$ even after truncation. Every other direct use of `safe` invokes the length alternative. Both alternatives persist when passing down this evidence to the auxiliary levels. In the bounded case of §2 the uniform length saving gives the result when $n\ge H$. If $r\ge a$ but $n<H$, we also need that either $n$ or $j$ is comparable with $b$. The only such call, `Level.offset`, starts both comparisons at or after $S$, with $j\ge S+a$. We justify $S+a\ge b/128$ below. Equivalently keep the original start condition alongside the lag condition, using $(r\ge a\text{ and }j\ge S+a)$ or $n\ge H$. In the unbounded case §4 supplies the lag saving.
* **Counts.** Use $3p(m+2)+16<5(m+2)+3e$ only where `Level.charge` actually needs it. The charge applications have $b\le m\le4b+i+k$, where $i$ is the extra discarded length and $k$ the extra branch count. `normal` uses $\max(b,H+\max(g,k))$, `failedCost` uses $\max(b,H+k)+i$, `fullCost` uses $\max(b,H+k)$, and the direct call in [Branches](FiveThirds/Branches.lean) uses $H+a+b$. Before using the upper complexity bound, the reserve and prefix injection already give
$$
                    p(m+2)\ge m+1+U+i+k.
$$
The injection uses the just stated match test at length at least $H$, with the original guard $S+i\le m+2+e$. If $m+2>32b$, then $i+k\ge m-4b$ contradicts $p(m+2)\le7(m+2)/4$ for large $b$. All other tests are covered by $e(b)$. The auxiliary paired level of [Coupling](FiveThirds/Coupling.lean) has longer return at most $2(a+b)\le4b$. Its tests fit within $128b$ and it calls no further pairing. The next auxiliary level used in `auxiliaryFalse` only needs position.

Here is the extra initial-position check for the bounded case. Preserve $D\le32(S+a)$. Initially the two comparisons of period $a$ in `frontMarks` with $n<j+E$ give $2H\le 2S+4a+b+2E$. Since $b\le 7H/4+1$ and $D\le3H/4+1$, this suffices. Thus $b\le2(U+E)$ implies $S+a\ge b/128$ at large scales. When $j\ge S+a$, either $n\ge b/512$, or $j-n$ is already linear in $b$. This gives the stated test for every $e\le R(b)$ after choosing $C_0$ large enough.

The regrouping gives $a'\in\{a,b\}$, $b'=a+b+L$, $D'=D+L$, $H'=H+a'$ and $S'\ge S$, with $L\ge0$ a multiple of the grouped return. Its normal cost is $3(W+L)<2\max(b,H+\max(g,L))$, giving $L<4b$ and $b'<6b$. For the position check, if $L=0$ the old bound persists. If $a'=b$ then $D'<6a'$. Otherwise $L>0$ gives $L\ge b$ and $3W+L<2H$, since $g\le b$. The strict position bound $2W>b$ gives $H>5b/4$, hence $a>b/4$ and $D'<24a'$.

Choose the actual regrouping using $R(b)$. Its facts about the word and all numerical tests in `Change` persist for each smaller $e\ge e(b)$, since those tests put lower bounds on $W$. The calculation in `upgrade` giving $U'-e<b'$ uses the incoming room, the positional tests and the moved cost at that $e$. It holds in particular at $e(b)$ and thus at all savings on the next interval. The reserve and the nonrecurrent prefix do not depend on the choice of $e$. This constructs one sequence of actual levels. The induction for the unbounded case uses the next section simultaneously.


## 4. The shorter return cannot fall far behind

This is the key step when $d(k)$ is unbounded. On the initial level $b\le2k_0\le24a$. On every later level we maintain

$$
                              b\le576a.                                \tag{1}
$$

First see why this gives the lag test at the current level using only the previous layouts. If $r\ge a$ we are done. For $n\ge H$ we claim $r\ge b/2^{18}$. If $H<6b_0$, with $b_0$ the initial longer length, then $b\le8H<48b_0\le96k_0$ and $r\ge d(k_0)\ge k_0/12$. Otherwise take the last preceding level with $6b_i\le H$. It exists, and $H\le 2b$ ensures it is earlier. As $b_{i+1}<6b_i$, we have $b_i>H/36$. Every length-$H$ factor contains a complete marker from that level, at or after its first designated visit. Indeed $S_i+g_i+b_i+H_i\le6b_i$. A second copy at lag $r$ would give a second visit at that same distance. The next visit cannot be closer than $a_i$ (`lag`). Hence
$$
                r\ge a_i\ge b_i/576>H/(36\cdot576)\ge b/(8\cdot36\cdot576).
$$
The first delay hypothesis gives $j-n\ge f(b)-O(1)$ and proves the test up to $R(b)$.

We now verify (1) at the next level. The first step gives $b_1\le144a_1$ and $W_1<b_1$. On subsequent levels use the actual arithmetic state in [Cuts](FiveThirds/Cuts.lean) at $e=e(b)$, with $w=U-e$. Its defining constraints include $b<2w$ and $w<b$. For a single transition we can subtract the input deficit from both deficits as in [Transitions](FiveThirds/Transitions.lean). This gives a valid step. The output position at the old saving follows from the incoming match test since $a,H,S$ have not decreased. Thus it is available **before** checking the stronger match test at the new scale.

Put $B(a,g,w)=4w$ if $a+g<w$ and $2w$ otherwise. Keep (1) and the extra condition $B\le576a$ when $b\ge4a$. This holds after the first step. A step replacing $a$ by $b$ or starting at $b<4a$ resets the estimate by $b'<6b$. Otherwise, when $a'=a$ and $b\ge4a$, a positive addition $L$ to the deficit is impossible by the normal cost, as that would imply $a>b/4$. The remaining possibilities have tags `s` and `j`.

* `s` keeps $w$ fixed and does not decrease $g$.
* `j` requires $a+g<w$, changes $w$ to $w+g<2w$, and sets $g'=b$. Since $w'<b'=a+b$, the new budget is $2w'$.

Thus the budget cannot increase. Replacing the old saving by $e(b')\ge e(b)$ can only decrease $w'$ and its budget. These are `short_budget` and `keep_sized`. This proves the induction, including all the lag tests at the new scale. In fact in this case the same marker argument shows $d(n)\ge c n$ for every sufficiently large $n$, with an absolute $c>0$.

## 5. Finishing with the finite eliminations

Discard the initial level. The proof now uses [Elimination](FiveThirds/Elimination.lean) on short blocks of the sequence, as follows. In any block of at most eleven steps take the common saving $e=e(b_t)$ at its last level. It lies in each interval $[e(b_i),R(b_i)]$ since $b_t\le6^{11}b_i$ and $f(b_i)-e(6^{11}b_i)$ tends to infinity. Subtract the initial deficit $D_0$ of this block from all the deficits used by the arithmetic states. Then $0\le D_i-D_0\le U_i-e$ since $S_i,D_i$ are nondecreasing and $U_0\ge e$. The transition lemmas give the corresponding finite walk. Start with the ordinary first-gap flag. Use the forced flag for the next step whenever required by the fourth comparison at a moved cut. The tags refer to the actual regroupings and are determined by which return is kept, whether the cutoff moves, and whether $L>0$. Thus overlapping finite walks give the same tags, even if their savings differ.

The positional inequality at $R(b)$ gives $2U-b>2R(b)$. In particular $2U-b$ tends to infinity and exceeds $2e(Cb)$ by a quantity tending to infinity for every fixed positive integer $C$. The rest uses precisely the three finite tests of lengths 5, 7 and 11.

1. Long steps ($a'=b$) occur infinitely often. Otherwise $a$ is eventually constant while $b$ grows without bound. For large $b$ the budget argument of §4 then applies at every step, contradicting $b<2w$. This also works in the bounded case without having assumed (1).
2. A pair of consecutive `L` steps would persist forever by the five-step exclusion. On that tail $S$ is fixed. On any sufficiently late three steps use one $e$ chosen as above, now with arithmetic deficit $d=D-e$. Then $2d\ge b$ at each input, since $2U-b-2e>2S$. The full cost of each step after the preceding stationary long step gives $3(d+L)<2b$ or $5d+L<2(a+b)$, since $w\ge d$. Also $L=a$ or $L\ge2a$, $a'=b$, $b'=a+b+L$ and $d'=d+L$. These are the hypotheses of `Sharp.noThree`, a contradiction.
3. With those pairs excluded, the eleven-step exclusion at any long step forces a `v,l` pair. The seven-step exclusion repeats it indefinitely. Across each such pair $U'=U+g+a$ and $b'=2(a+b)$, and after the first pair $2g=b$ at each pair start by the three-step calculation `Chain.cycle`. Hence $2U-b$ is constant along those starts. This contradicts its divergence.

This proves the transfer theorem and the stated Rule 30 bound.

## Consequences and limits

Any exact finite-window decoder emitting a constant $r>0$ letters per step transfers the logarithmic conclusion to its input. If the input complexity is $p_z$, then $p_x(n)\le r p_z(\lceil n/r\rceil+w)+O(1)$ for a fixed window allowance $w$. **In the input length the guaranteed coefficient is divided by $r$**. Thus, conditional on a center period $r$, the successive packets of $r$ western neighbor bits, or of the eastern bits at all white phases of each period, have $3p_z(m)-5m\ge(24/r)\log_2 m-O(1)$ infinitely often. The packet and clock phase reconstruct the three-letter signal. For a one-letter-per-step decoder the coefficient is unchanged.

The proof does not improve the slope $5/3$. Even the factor three in the transfer cannot be increased in this generality for $f(n)=8\log_2 n$. In the [sparse construction](ADDITIVE.md) set $d_k=\lceil f(a_k)\rceil$, starting sufficiently far out. Its zero-block matches satisfy $j-n\ge d_k$ when the later occurrence is in gap $k$, with $j\le2a_k$. One-visible-letter matches ending with their visible 1 at $a_k$ satisfy $j-n\ge d_{k-2}$ with $j\le4a_{k-2}$. Two 1s determine the position. Thus even the uniform $j-n\ge f(j)-O(1)$ holds, while the upper count there gives $3p(n)-5n\le3 f(n)+O(1)$. This is a word example. No such upper bound is proved for Rule 30.
