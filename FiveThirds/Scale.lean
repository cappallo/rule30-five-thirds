module

public import FiveThirds.Infinite

@[expose] public section

/-! # Scale lemmas for the logarithmic excess argument

These are the combinatorial lemmas used in LOGARITHMIC.md. The quantitative
transfer and the numerical moving-edge estimate in that note are on paper. -/

namespace Five
namespace Scale
open scoped Classical
set_option maxHeartbeats 2000000
variable {α : Type} [Fintype α] {x : Nat → α} {n k i j q r : Nat}

/-- A return of length n at distance q, anywhere in the word. -/
def Hit (x : Nat → α) (n q : Nat) : Prop := 0 < q ∧ ∃ i, Same x i (i+q) n

/-- Extend a match up to its first right disagreement. -/
theorem extend (del : Delayed x) (lt : i < j) (w : Same x i j n) :
    ∃ m, n ≤ m ∧ Diverge x m i j := by
  obtain ⟨M,h⟩ := delayedApart del lt
  have ex : ∃ m, x (i+m) ≠ x (j+m) := by
    apply Classical.byContradiction
    intro bad
    exact h fun t _ => Classical.byContradiction fun ne => bad ⟨t,ne⟩
  let m := Nat.find ex
  have ne : x (i+m) ≠ x (j+m) := Nat.find_spec ex
  refine ⟨m, ?_, ?_, ne⟩
  · exact Nat.le_of_not_lt fun small => ne (w m small)
  intro a ha
  exact Classical.byContradiction fun t => Nat.find_min ex ha t

/-- When there is a unique right-special k-block, two short returns use
the same periodic template. The longer match can use the smaller lag. -/
theorem shorten (del : Delayed x) (one : Inc x k)
    (small : Hit x k q) (ok : q ≤ r) (fit : q+r ≤ k)
    (kn : k ≤ n) (w : Same x i (i+r) n) : Same x i (i+q) n := by
  obtain ⟨hq,u,hu⟩ := small
  obtain ⟨s,d⟩ := eventuallyDiverge del (by omega) hu
  obtain ⟨m,nm,h,ne⟩ := extend del (by omega) w
  let z := i+r+(m-k)
  have endD : Diverge x k z (i+(m-k)) := by
    refine ⟨(h.skip (m-k) (by omega)).symm,?_⟩
    rw [show z+k=i+r+m by unfold z;omega, show i+(m-k)+k=i+m by omega]
    exact Ne.symm ne
  have eq : Same x z (u+s) k := block_eq.mp (one.common d endD)
  have atEnd (t : Nat) (ht : t+q < k) : x (z+t) = x (z+(t+q)) := by
    rw [eq t (by omega),eq (t+q) ht, d.1 t (by omega),
      show u+q+s+t=u+s+(t+q) by omega]
  -- Propagate the short period back by r to the initial position.
  have back (t : Nat) (ht : t+q < m+r) : x (i+t) = x (i+(t+q)) := by
    generalize hd : m+r-t = a
    induction a using Nat.strong_induction_on generalizing t with
    | h a ih =>
      by_cases v : m+r ≤ t+k
      · have e := atEnd (i+t-z) (by unfold z; omega)
        rwa [show z+(i+t-z)=i+t by unfold z;omega,
          show z+(i+t-z+q)=i+(t+q) by unfold z;omega] at e
      have f := ih (m+r-(t+r)) (by omega) (t+r) (by omega) rfl
      rw [h t (by omega),h (t+q) (by omega),
        show i+r+t=i+(t+r) by omega, show i+r+(t+q)=i+(t+r+q) by omega]
      exact f
  intro l hl
  rw [show i+q+l=i+(l+q) by omega]
  exact back l (by omega)


/-- A unit increment occurs in every sufficiently large band [N,5N]. -/
theorem band (del : Delayed x) (pos : 0 < n)
    (low : 4*p x (5*n) ≤ 7*(5*n)) :
    ∃ k, n ≤ k ∧ k < 5*n ∧ Inc x k := by
  have lower (i : Nat) : i ≤ pR x i := by
    induction i with
    | zero => omega
    | succ i ih => have := increments del i; omega
  have start := lower n
  have inc := recurrent_le x n
  by_contra bad
  have cost (l : Nat) (hl : n+l ≤ 5*n) : n+2*l ≤ p x (n+l) := by
    induction l with
    | zero => simp only [Nat.add_zero,Nat.mul_zero];omega
    | succ l ih =>
      have a := hasBranch del (n+l)
      have b := Finset.card_le_card (rsub x (n+l))
      have c := allCost x (n+l)
      have t : ¬ Inc x (n+l) := fun eq => bad ⟨_,by omega,by omega,eq⟩
      unfold Inc at t
      have e := ih (by omega)
      rw [← Nat.add_assoc]
      omega
  have a := cost (4*n) (by omega)
  rw [show n+4*n=5*n by omega] at a
  omega

/-- Unbounded minimum return distances imply comparable return
distances at arbitrarily large unit increments. -/
theorem comparable (del : Delayed x) (low : ∃ N, ∀ n, N ≤ n → 4*p x n ≤ 7*n)
    (away : ∀ Q, ∃ n, ∀ q, Hit x n q → Q < q) (M : Nat) :
    ∃ k, M ≤ k ∧ Inc x k ∧ ∀ q, Hit x k q → k ≤ 12*q := by
  obtain ⟨N,bnd⟩ := low
  by_contra bad
  have sm (k : Nat) (le : M ≤ k) (h : Inc x k) :
      ∃ q, Hit x k q ∧ 12*q < k := by
    by_contra z
    exact bad ⟨k,le,h,fun q u => Nat.le_of_not_lt (fun t => z ⟨q,u,t⟩)⟩
  obtain ⟨k,hk,_,one⟩ := band del (show 0 < M+N+1 by omega) (bnd _ (by omega))
  obtain ⟨Q,hit,small⟩ := sm k (by omega) one
  have follow (t : Nat) :
      ∃ m, k+t ≤ m ∧ Inc x m ∧ ∃ q, Hit x m q ∧ q ≤ Q := by
    induction t with
    | zero => exact ⟨k,by omega,one,Q,hit,le_refl _⟩
    | succ t ih =>
      obtain ⟨m,hm,atM,q,hq,lq⟩ := ih
      obtain ⟨r,hr,lr,atR⟩ := band del (show 0 < m+1 by omega) (bnd _ (by omega))
      obtain ⟨v,hv,lv⟩ := sm r (by omega) atR
      refine ⟨r,by omega,atR,?_⟩
      by_cases less : v ≤ Q
      · exact ⟨v,hv,less⟩
      obtain ⟨_,i,w⟩ := hv
      exact ⟨q,⟨hq.1,i,shorten del atM hq (by omega) (by omega) (by omega) w⟩,lq⟩
  obtain ⟨n,hn⟩ := away Q
  obtain ⟨m,hm,_,q,⟨pq,i,w⟩,le⟩ := follow n
  exact Nat.not_lt_of_ge le (hn q ⟨pq,i,w.take (by omega)⟩)

/-- Any sufficiently long repeated window contains a directed marker.
The next visit is at distance at least the shorter return. -/
theorem lag {u : Data} (f : Layout x u) (p : 0 < r) (w : Same x i (i+r) n)
    (len : u.first+u.b+u.H ≤ n) : u.a ≤ r := by
  obtain ⟨z,d,l,t,v,o,g⟩ := f.through (show u.first ≤ u.first+i by omega)
  have bound : d ≤ u.b := by unfold Data.ok at o; have := f.ord; omega
  have a := f.finish o g
  have e : Same x (z+d) (z+d+r) u.H := by
    have b := w.skip (z+d-i) (m:=u.H) (by omega)
    rwa [show i+(z+d-i)=z+d by omega,show i+r+(z+d-i)=z+d+r by omega] at b
  obtain ⟨t',o',g'⟩ := f.cover _ (by omega) a
  have z' := f.loop t' o'
  have le : u.a ≤ t' := by unfold Data.ok at o'; have := f.ord; omega
  by_contra h
  have y := (g'.take (m:=u.H) (by omega)).trans (e.trans (g'.skip r (m:=u.H) (by omega)).symm)
  exact z'.gap r p (by omega) y

end Scale
end Five

namespace Five.Scale
open Cuts
set_option maxHeartbeats 6000000

/-- At a cutoff move of type j the allowance can increase, but its
new remainder prevents another such move while the small gap persists. -/
def budget (a g w : Nat) := if a+g < w then 4*w else 2*w

theorem budget_mono {a g w v : Nat} (h : v ≤ w) :
    budget a g v ≤ budget a g w := by
  unfold budget
  split <;> split <;> omega

theorem short_budget {s t : State} {z : Tag} (v : Valid s) (u : Valid t)
    (h : NextTo s z t) (same : t.a = s.a) (high : 4*s.a ≤ s.b) :
    budget t.a t.g t.w ≤ budget s.a s.g s.w := by
  obtain ⟨_,_,_,_,_,_,_,_⟩ := validFields v
  obtain ⟨_,_,_,_,_,_,_,_⟩ := validFields u
  have e := h (fun o y => o=z ∧ y=t) ⟨rfl,rfl⟩
  obtain ⟨a,b,d,w,g,f⟩ := s
  unfold budget
  cases f <;> simp only [Next] at e <;> grind (splits := 16)

/-- This invariant tolerates a larger saving at the next level.
The fields a, b and g do not depend on the choice of saving or flag. -/
def Sized (a b g w : Nat) := b ≤ 576*a ∧ (4*a ≤ b → budget a g w ≤ 576*a)

theorem begin_sized {a b g w : Nat} (sm : b ≤ 144*a) (tight : w < b) :
    Sized a b g w := by
  unfold Sized budget
  split <;> omega

theorem keep_sized {s t : State} {z : Tag} {w : Nat}
    (v : Valid s) (u : Valid t) (h : NextTo s z t) (up : t.b ≤ 6*s.b)
    (down : w ≤ t.w) (bound : Sized s.a s.b s.g s.w) :
    Sized t.a t.b t.g w := by
  obtain ⟨_,_,_,tight,low,_,_,_⟩ := validFields u
  by_cases same : t.a = s.a
  · by_cases high : 4*s.a ≤ s.b
    · have b := (short_budget v u h same high).trans (bound.2 high)
      have b' := (budget_mono down).trans b
      refine ⟨?_,fun _ => b'.trans (by omega)⟩
      unfold budget at b
      split at b <;> omega
    exact begin_sized (by omega) (by omega)
  have eq : t.a = s.b := by
    have e := h (fun o y => o=z ∧ y=t) ⟨rfl,rfl⟩
    obtain ⟨a,b,d,r,g,f⟩ := s
    cases f <;> simp only [Next] at e <;> grind (splits := 16)
  exact begin_sized (by omega) (by omega)

end Five.Scale
