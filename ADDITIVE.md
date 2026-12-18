# Unbounded excess above five thirds

Let $p_x(n)$ count the distinct length-$n$ factors of a one-sided word on a finite alphabet, including the factors at the very beginning. Say that repetitions are **delayed** if for every $K$, all sufficiently long equal blocks of length $n$ starting at $i<j$ satisfy $j\ge n+K$.

[FiveThirds/Infinite.lean](FiveThirds/Infinite.lean) proves the following stronger conclusion under the delay hypothesis from [Trevor Cappallo’s paper](https://hexagonmath.org/pdf/2612.01802v1).

$$
\forall B,N\in\mathbb N\quad\exists n\ge N\quad 3p_x(n)>5n+B.
$$

In plain terms, draw any line of slope $5/3$, however far above the origin. The block count goes above that line at arbitrarily large lengths. A lower bound of $5/3$ on the upper limiting ratio alone would allow the count to stay below the line forever.

| Lean theorem | Scope |
| --- | --- |
| `Five.delayed_excess` | Every word satisfying the delay hypothesis |
| `Five.rule30_excess` | Every integer site in every Rule 30 evolution with a leftmost black cell |
| `Five.singleton_excess` | Every integer site for the single black initial cell |

The Rule 30 conclusions hold separately for the adjacent pair $(L,R)$ and for $(L,L\lor R)$. The second reading hides the right bit whenever the left bit is black. The existing proof supplies delay for both. The single center column remains open. The statement permits dips at other lengths and does not assert an upper limiting ratio strictly greater than $5/3$.

## How the proof handles a constant above the line

Suppose $3p_x(n)<5n+B$ eventually. Choose $e=B+20$, so that $3p_x(n)+16<5n+3e$ at large lengths. Where can we use the saving of $e$ offered by delay? One cannot assume $n+e<j$ for *all* matches, since small blocks may repeat immediately.

1. **Start far enough along the sequence of lengths.** Delay gives thresholds $N,L$ such that $n+e<j$ whenever either $n\ge N$ or $j\ge L$. For the second threshold it suffices to take $L=N+e+1$. A weaker estimate $n<j+E$ holds everywhere for a fixed $E$.
2. **Control short comparisons at the first level.** The proof of [`firstLevel`](FiveThirds/Regroup.lean) takes a long marker of length $H$ with return lengths $a<b$, beginning the decomposition at position $S$. The cut may lie $f$ places into the first gap and leave $g$ places of it. We have $f+g\le b$ and $a+b\le p_x(H)+1$. If $S+a<L$, comparing the period-$a$ portions of the markers on the two sides of this cut gives $H-a\le S+a+f+E$ and $H-a\le S+a+g+E$. Hence $b\ge 2H-O(1)$, contradicting $a+b\le 5H/3+O(1)$. Thus $S+a\ge L$.
3. **Keep the saving at every regrouping.** The short comparisons have second start at least $S+a$. All other comparisons for the positional and counting bounds have length at least $H$. The quantities $S,a,H$ never decrease. We can therefore use $W=S+D-e$, with $D=a+b-H$, in [the counting argument](FiveThirds/Counting.lean). The existing large-return estimate ensures $S+D\ge e$. The subtraction compensates for the constant in our assumed upper bound.
4. **Reuse the finite arithmetic proof.** At the start of the infinite chain set $\delta=D_0$. Use $d=D-\delta$ throughout [the transitions](FiveThirds/Transitions.lean). Since $S$ and $D$ never decrease, $0\le d\le W$. Differences of $d$ are unchanged, and the cost inequalities involving $d$ remain valid. The divergence of $2W-b$ survives a fixed shift. The same [elimination theorem](FiveThirds/Elimination.lean) now gives the contradiction.

## A direct consequence for fixed output lengths

Suppose that a width-$w$ window on a word $z$ emits exactly $r>0$ symbols per step and the concatenation is a tail of $x$. A length-$n$ output block is determined by its initial offset in one output string and at most $\lceil n/r\rceil+w$ input letters. Consequently

$$
p_x(n)\le O(1)+r\,p_z(\lceil n/r\rceil+w).
$$

An eventual bound $3p_z(m)\le 5m+O(1)$ would give the same bound on $x$. Thus the additive conclusion passes to $z$. This last deduction is on paper. The Lean theorem for arbitrary output lengths, including erasures, still asserts the original slope bound.

## How slowly can the excess grow?

This paper argument specializes the sparse construction in Cappallo’s paper. For **any** eventually positive function $F(n)\to\infty$, there is a delayed binary word with $3p(n)-5n\le F(n)$ eventually. Replace $F$ by a nondecreasing positive lower bound on a tail. Start with a sufficiently large $a_1$ and put ones exactly at

$
a_{k+1}=2a_k-d_k,\qquad
d_k=\left\lfloor\min\left(\sqrt{a_k},F(\lfloor a_k/2\rfloor)/10\right)\right\rfloor .
$

The gaps $G_k=a_{k+1}-a_k$ are strictly increasing, $G_k\sim a_k$, and $d_k\to\infty$. Two ones identify a unique gap and hence the starting position. A long all-zero block in gap $k$ starts at $j\ge a_k+1$ and has length $n<G_k$, so $j-n$ diverges. For equal blocks with one 1 at offset $c$, let the later 1 be at $a_k$. The earlier block gives $n\le c+G_{k-1}$ and, for large $k$, $c<G_{k-2}$ (the initial prefix is fixed). Hence $j-n\ge a_{k-1}-2G_{k-2}=d_{k-2}$. This proves delay.

For $G_k\le n<G_{k+1}$, zero or one 1 gives $n+1$ possibilities. Count the others by their first two ones. All first ones through $a_{k-1}$ give at most $a_{k-1}+1$ possible starts. For first one $a_k$ there are at most $\min(G_{k-1},n-G_k)$. Therefore

$
3p(n)-5n\le 6+3a_{k-1}+3\min(G_{k-1},n-G_k)-2n.
$

The right side peaks at $n=G_{k-1}+G_k$ with value $6+d_{k-1}+2d_k\le F(n)$ for large $k$ (use $n\ge G_k\ge a_k/2$). In particular no prescribed divergent rate follows from delay alone. This construction concerns general words. Realizability by a Rule 30 observation is a separate question.

OpenAI Codex developed this extension of the five-thirds proof for Trevor Cappallo. The separate audit and challenge concern the scope of Corollary 11.3.
