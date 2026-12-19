module

public import FiveThirds.Transitions
public import FiveThirds.Elimination
public import Mathlib.Data.Fintype.Prod

@[expose] public section

/-! ## Infinite -/

section
open scoped Classical
noncomputable section
namespace Five
set_option maxHeartbeats 2400000
set_option linter.unusedSectionVars false
variable {α : Type} [Fintype α] {x : Nat → α} {u v : Data} {i j n a b m t k l r s e z g : Nat}

open Cuts

structure Point (x : Nat → α) [Fintype α] (e : Nat) where
  data : Data
  flag : Initial
  level : Level x e data
  tight : data.W e<data.b
  fit : Fits x data flag

namespace Point
def view (y : Point x e) (δ : Nat) := state y.data e δ y.flag
theorem good (y : Point x e) (δ : Nat) (h : e ≤ y.data.S+δ) :
    Valid (y.view δ) := valid y.level y.tight y.fit δ h

theorem startCapped (del : Delayed x) (low : Ceiling x) : ∃ e, Nonempty (Point x e) := by
  obtain ⟨e,u,w⟩ := firstLevel del low
  obtain ⟨v,_,_,_,s⟩ := w.step del
  obtain ⟨f,t⟩ := fits x s.lev
  exact ⟨e,⟨v,f,s.lev,s.tight,t⟩⟩

theorem start (del : Delayed x) (low : Costs x) : ∃ e, Nonempty (Point x e) :=
  startCapped del low.ceiling

def rel (y z : Point x e) (o : Tag) :=
  (∀ δ, δ ≤ y.data.D → NextTo (y.view δ) o (z.view δ)) ∧
  (o=.L → Large x e y.data z.data) ∧ y.data.S ≤ z.data.S ∧ y.data.D ≤ z.data.D

theorem succ (del : Delayed x) (y : Point x e) :
    ∃ z o, rel y z o := by
  obtain ⟨v,_,_,_,s⟩ := y.level.step del
  have h : Link x e y.data v y.flag := by
    have f := y.fit
    cases he : y.flag <;> rw [he] at f
    · exact s.short y.level y.tight f
    · exact s.long y.level y.tight f
    · exact s.forced y.level y.tight f
  obtain ⟨g,o,fit,large,link⟩ := h
  have hS : y.data.S ≤ v.S := by
    cases s.act <;> unfold Data.first at * <;> omega
  have hD := s.D
  exact ⟨⟨v,g,s.lev,s.tight,fit⟩,o,link,large,hS,by dsimp;omega⟩

theorem run (del : Delayed x) (y : Point x e) :
    ∃ (z : Nat → Point x e) (o : Nat → Tag), ∀ i, rel (z i) (z (i+1)) (o i) := by
  let step := fun y : Point x e => Classical.choose (succ del y)
  have ok (y : Point x e) : ∃ o, rel y (step y) o := Classical.choose_spec (succ del y)
  let z : Nat → Point x e := Nat.rec y (fun _ v => step v)
  exact ⟨z,fun i => Classical.choose (ok (z i)),fun i => Classical.choose_spec (ok (z i))⟩

theorem two {y z u : Point x e} (h : Large x e y.data z.data) (l : Large x e z.data u.data)
    (δ : Nat) (cap : δ ≤ z.data.D) (pay : e ≤ z.data.S+δ) :
    let s := z.view δ
    let t := u.view δ
    s.w+t.d=t.w+s.d ∧ ∃ L, (L=s.a ∨ 2*s.a≤L) ∧ t.a=s.b ∧ t.b=s.a+s.b+L ∧ t.d=s.d+L ∧
      (3*(s.d+L)<2*s.b ∨ 5*s.d+L<2*(s.a+s.b)) := by
  obtain ⟨m,_,v,hm⟩ := h
  obtain ⟨n,hn,w,hs⟩ := l
  have pa := v.free y.level hm rfl
  have cost := z.level.fullCost pa w.q.toOriented w.q.quiet
  have tot := z.level.total
  have dt := w.D
  dsimp only [view,state]
  refine ⟨by unfold Data.W; omega,n*z.data.a,?_,w.A,w.B,by omega,?_⟩
  · by_cases t : n=1
    · left;rw [t,Nat.one_mul]
    exact .inr (Nat.mul_le_mul_right _ (by omega))
  unfold Data.W at cost
  omega

theorem falseOf (del : Delayed x) (y : Point x e) : False := by
  obtain ⟨z,o,h⟩ := run del y
  let δ := (z 0).data.D
  have bounds (i : Nat) : e ≤ (z i).data.S + δ ∧ δ ≤ (z i).data.D := by
    induction i with
    | zero => exact ⟨(z 0).level.enough, le_refl _⟩
    | succ i ih =>
      obtain ⟨hs,hd⟩ := (h i).2.2
      omega
  have c : Chain (fun i => (z i).view δ) o :=
    ⟨fun i => (z i).good δ (bounds i).1, fun i => (h i).1 δ (bounds i).2⟩
  apply impossible c
  refine ⟨?_,fun i p q => two ((h i).2.1 p) ((h (i+1)).2.1 q) δ
    (bounds (i+1)).2 (bounds (i+1)).1⟩
  intro K
  obtain ⟨E,sh⟩ := shifted del
  obtain ⟨N,b⟩ := largeExcess del (K+2*e+2*E)
  refine ⟨N,?_⟩
  intro i hi
  have w := (z i).level
  obtain ⟨r,hr,g,_⟩ := w.firstPos
  have inc : i ≤ (z i).data.b := c.growth i
  have := b (w.frontMarks hr g) (w.third hr g) w.total sh
    ((Nat.add_comm _ _).trans w.offEq) (Nat.le_trans hi inc)
  dsimp only [view,state,Data.W]
  omega
end Point

/-- The excess 3p(n)−5n is unbounded above on every tail of lengths. -/
def Excess (x : Nat → α) : Prop :=
  ∀ B N : Nat, ∃ n, N ≤ n ∧ 5*n+B < 3*p x n

theorem delayed_excess (h : Delayed x) : Excess x := by
  intro B N
  by_contra bad
  have cap : Ceiling x := by
    refine ⟨B+1,N,?_⟩
    intro n hn
    have : ¬5*n+B < 3*p x n := fun g => bad ⟨n,hn,g⟩
    omega
  obtain ⟨_,⟨y⟩⟩ := Point.startCapped h cap
  exact y.falseOf h

theorem delayed_fiveThirds (h : Delayed x) : FiveThirds x := by
  by_contra bad
  obtain ⟨_,⟨y⟩⟩ := Point.start h (costs bad)
  exact y.falseOf h
end Five
end
end

/-! ## Rule30 -/

section
namespace Five
/-- For every seed with a leftmost one, at every fixed site, the
three-symbol masked observation has upper complexity slope at least 5/3. -/
theorem mask_fiveThirds {x : Int → Bool} {b : Int}
    (hb : x b = true) (hz : ∀ j < b, x j = false) (i : Int) :
    FiveThirds (Mask x i) := delayed_fiveThirds (maskDelay hb hz i)

/-- The adjacent-column version of the same lower bound. -/
theorem pair_fiveThirds {x : Int → Bool} {b : Int}
    (hb : x b = true) (hz : ∀ j < b, x j = false) (i : Int) :
    FiveThirds (Pair x i) := delayed_fiveThirds (pairDelay hb hz i)

def singleton (i : Int) : Bool := decide (i=0)

theorem singleton_fiveThirds (i : Int) :
    FiveThirds (Mask singleton i) ∧ FiveThirds (Pair singleton i) := by
  have z : ∀ j < (0 : Int), singleton j = false := by
    intro j hj
    simp [singleton,show j≠0 by omega]
  exact ⟨mask_fiveThirds (by decide) z i,pair_fiveThirds (by decide) z i⟩


/-- Every initial row with a leftmost black gives unbounded additive
excess over 5n/3 for both observations, at each fixed site. -/
theorem rule30_excess {x : Int → Bool} {b : Int}
    (hb : x b = true) (hz : ∀ j < b, x j = false) (i : Int) :
    Excess (Mask x i) ∧ Excess (Pair x i) :=
  ⟨delayed_excess (maskDelay hb hz i), delayed_excess (pairDelay hb hz i)⟩

theorem singleton_excess (i : Int) :
    Excess (Mask singleton i) ∧ Excess (Pair singleton i) := by
  have z : ∀ j < (0 : Int), singleton j = false := by
    intro j hj
    simp [singleton,show j≠0 by omega]
  exact rule30_excess (b:=0) (by decide) z i

end Five
end
