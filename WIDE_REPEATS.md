# Widely separated repeats and the excess above five thirds

OpenAI Codex for Trevor Cappallo, 19 December 2026. An extension of [Cappallo’s first-repetition method](https://hexagonmath.org/pdf/2612.01802v1) and the [logarithmic transfer](LOGARITHMIC.md).

**Theorem.** Start Rule 30 on the integers with a leftmost black cell. Observe the bit $L$ at any fixed site and the bit $R$ one site to its east. For either time series $(L,L\lor R)$ or $(L,R)$ let $p(n)$ count distinct length-$n$ blocks, including transient blocks. At arbitrarily large lengths,

$$
  3p(n)-5n \ \ge\ 102\bigl(\log_2 n+\log_2\log_2 n\bigr)-O(1).
$$

Thus the coefficient of the correction to $5n/3$ in **$p(n)$ itself** is 34. The constants can depend on the initial row and site. This includes the single black seed and requires no periodicity hypothesis. It leaves open the complexity of the center alone and whether the limiting upper slope for these observations exceeds $5/3$.

**Proof status.** This is a paper argument with a finite graph check. The existing Lean proof establishes [delay](FiveThirds/Observation.lean), [unbounded excess](ADDITIVE.md) and [some of the scale lemmas](FiveThirds/Scale.lean). The quantitative transfer, the edge argument and the numerical coefficient here are outside Lean. The [edge supplement](supplement/WIDE_EDGE.md) includes the calculation, its scope and reproduction instructions.

## 1. Why the distance between copies suffices

Let $x$ be an infinite one-sided word over a finite alphabet. A match consists of equal blocks of length $n$ beginning at $i<j$, with lag $r=j-i$. Assume **delay**, meaning that $j-n$ tends to infinity uniformly over matches as $n$ tends to infinity. Suppose $f$ on positive integers is nondecreasing, unbounded and sublinear, with $f(2t)-f(t)=O(1)$. Assume only the uniform quantitative bound

$$
                          j-n\ge f(r)-O(1).                       \tag{1}
$$

Then at arbitrarily large $n$,

$$
                    3p_x(n)-5n\ge 3f(n)-O(1).                    \tag{2}
$$

The [previous transfer, §1](LOGARITHMIC.md#1-transfer-theorem-and-the-obstacle-at-small-lags) also asked for a quantitative bound $j-n\ge f(n)-O_r(1)$ at each fixed lag. If no fixed nonempty word occurs to arbitrarily high powers, every fixed lag admits only bounded match lengths. Indeed, a long match at lag $r$ yields a long $r$-periodic segment, and there are only finitely many words of length $r$. The previous transfer applies in this case.

It remains to handle arbitrarily high powers of a fixed word. If $\limsup p_x(n)/n>5/3$, sublinearity already gives (2). In the remaining case the [five-thirds theorem](FiveThirds/Infinite.lean) for delayed words gives exact upper slope $5/3$. We show that long copies of a periodic background are then interrupted in just one recurring way. Comparing consecutive interruptions will let us use (1) at a lag comparable with the block length.

## 2. One recurring transition

Use a periodic template of least period $q$ whose powers occur to unbounded height. Mark $z_i=0$ if $x[i,i+q]$ is a factor of that template, inclusive of both endpoints, and $z_i=1$ otherwise. Overlapping good windows have a common rotation because their overlap has length $q$. The binary word $z$ has unbounded zero runs, and delay excludes a final infinite zero run. Any stretch of $G$ zeros starting at $t$ gives a match in $x$ of length $G$ at $t,t+q$. Hence

$$
                              G\le t+O(1).                        \tag{3}
$$

Fix $2/3<\beta<3/4$. Eventually $p_z(n)\le p_x(n+q)\le(1+\beta)n$. Write $p_z^*(n)$ for the number of words occurring infinitely often. Form the directed graph of these length-$n$ words with recurrent length-$(n+1)$ words as edges from prefix to suffix. It is strongly connected by following a sufficiently late tail. The vertex $0^n$ has a self-loop and an exit. Thus $E(n)=p_z^*(n)-n$ is nondecreasing, and arbitrarily large $n$ have $p_z^*(n+1)-p_z^*(n)=1$ by the upper bound.

At such a length only $0^n$ branches, both forward and backward. There is exactly one simple excursion from $0^n$ back to itself apart from the loop. The appended letters are $w0^n$ for a word $w$ starting and ending in 1, of length $m$ with $p_z^*(n)=n+m$. In particular $m<n$. A tail consists of copies of $w$ separated by at least $n$ zeros.

### The gaps between these copies tend to infinity for some such length

Otherwise take arbitrarily large such $n$ with a least recurring separator length $L\ge n$. On a tail all separators have length at least $L$. The word $0^Lw0^L$ has two recurrent next letters, from gaps of length $L$ and longer gaps. For lengths $L+1$ through $2L+m$ its suffixes give a second branching vertex besides the all-zero word. Consequently

$$
                E(2L+m+1)\ge E(L)+L+m\ge L+2m.
$$

Let $S$ be one past the last start of a nonrecurrent $(L+1)$-word, or zero if there is none. Set $T=\max(L+S,2L+m+1)$. The first $S$ length-$T$ words are nonrecurrent and distinct since the last exceptional $(L+1)$-word appears at different final exceptional offsets. Hence

$$
                 S+L+2m\le S+E(T)\le\beta T.
$$

This rules out $T=L+S$. Starting at $S$ the recurrent excursion graph applies, and a gap of $n$ through $L-1$ zeros flanked by ones would be visible inside a recurrent $(L+1)$-word, which is impossible. A stretch of $L$ zeros therefore begins by $2S+m+O(1)$. In fact, from inside a copy of $w$ we spend at most $m$ letters reaching the next separator. From inside a separator we can first spend at most $S+O(1)$ zeros by (3). Applying (3) again gives $L\le 2S+m+O(1)$. Thus

$$
  \beta T\ge S+L+2m\ge \tfrac32(L+m)-O(1)\ge\tfrac34 T-O(1),
$$

contradicting the choice of $\beta$ as $L$ goes to infinity.

### The letters of the transition stabilize as well

Fix a resulting $w$ with gaps tending to infinity. Label each late copy by the corresponding letters of $x$ throughout the copy and $q+1$ letters on either side. This determines both periodic backgrounds in coordinates relative to the copy. If two different labels recur, each gives $N-O(1)$ distinct length-$N$ blocks by placing one isolated copy at all interior offsets. The mark word detects the offset and the block reads the label, so the sets are disjoint. That contradicts the upper slope. Eventually a single label remains.

Write $a_i$ for the successive starting positions of these copies. Take three consecutive late starts $u<v<h$. Equation (3) gives $v\le2u+O(1)$ and $h\le2v+O(1)$. Put $T=\max(v+1,h-u)+m+q+2$. Each length-$T$ window starting at $0\le j\le v$ contains two full marked copies, at $u,v$ for $j\le u$ and at $v,h$ otherwise. These words cannot recur since the gaps tend to infinity. They are distinct by delay since $T>v$. Recurrent words add at least $T-O(1)$ more by the recurrent graph of $z$ at length $T-q$. Therefore

$$
                            p_x(T)\ge T+v-O(1).
$$

The upper slope $5/3$ now forces $h-u\ge 3v/2-o(v)$. The bounds on $v$ and $h$ force $h/v\to2$ and $u/v\to1/2$. In particular $T=h-u+O(1)$. Setting $b_i=2a_i-a_{i+1}$ and taking $(u,v,h)=(a_{i-1},a_i,a_{i+1})$ yields

$$
          3p_x(T)-5T\ge 3v-2(h-u)-O(1)= b_{i-1}+2b_i-O(1).       \tag{4}
$$

## 3. Comparing the transitions themselves

Choose a fixed $K$ longer than the labeled transition and its margins. Compare the length-$n$ windows starting at $s$ and $s+r$, where

$$
 s=a_{i-1}+K,\qquad r=a_{i+1}-a_i,\qquad n=a_{i+1}-K-s .
$$

The first window isolates the transition at $a_i$. The second isolates the one at $a_{i+1}$ with the same margins, since successive late gaps are strictly increasing. The incoming periodic words agree in the two windows and so do the outgoing words. The incoming and outgoing phases can differ from one another. Thus the windows match, and (1) gives

$$
             b_{i-1}+3K=s+r-n\ge f(r)-O(1).
$$

This holds for **every** sufficiently late $i$. All the lengths $r,T,a_i$ here, and those one step later, differ only by bounded factors. Monotonicity and the doubling condition on $f$ allow any such rescaling at bounded cost. Applying the last estimate twice in (4) proves (2).

## 4. The Rule 30 input

For both observations, `maskDelay` and `pairDelay` in [Observation.lean](FiveThirds/Observation.lean) give delay. The [moving-edge argument](supplement/WIDE_EDGE.md) gives, for large $r$,

$$
      j-n \ge \min\{68\log_2 r,\ 34(\log_2 j+\log_2\log_2 j)\}-O(1).
$$

Since $j\ge r$, this implies (1) with $f(1)=0$ and $f(r)=34(\log_2 r+\log_2\log_2 r)$ for $r\ge2$. Delay covers bounded lags. Equation (2) gives the stated 102. This use of the edge estimate requires no corresponding improvement for individual short-lag matches.

The [fixed-output transfer](LOGARITHMIC.md#consequences-and-limits) still applies. If a fixed-window decoder emits $d$ letters of the observation per input letter, the coefficient for the input word is $102/d$ in its own block lengths. In particular, under a proposed eventual center period $d$, packets of $d$ western-neighbor readings suffice. The clock phase at packet boundaries and the center update recover the OR from the western bit and the next center bit. The same holds for packets of eastern readings restricted to white center phases, since a black center already fixes the OR. These packet conclusions are conditional.
