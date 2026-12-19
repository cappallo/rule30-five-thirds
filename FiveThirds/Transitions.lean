module

public import FiveThirds.Coupling
public import FiveThirds.Sequence

@[expose] public section

/-! ## Link -/

section
open scoped Classical
noncomputable section
namespace Five
set_option maxHeartbeats 2400000
set_option linter.unusedSectionVars false
variable {α : Type} [Fintype α] {x : Nat → α} {u v : Data} {i j n a b m t k l r s e z g : Nat}

open Cuts

def Fits (x : Nat → α) (u : Data) : Initial → Prop
  | .short => u.l=u.a
  | .long => u.l=u.b
  | .forced => u.l=u.b ∧ ¬ u.Gap x u.first u.b

/-- Subtract the same initial deficit δ from all later deficits.
This restores d ≤ w without changing the increments between levels. -/
def state (u : Data) (e δ : Nat) (f : Initial) : State :=
  ⟨u.a,u.b,u.D-δ,u.W e,u.g,f⟩

def Large (x : Nat → α) (e : Nat) (u v : Data) :=
  ∃ n, 0<n ∧ Step x e u v u.b u.a n ∧ v.S=u.S

def Link (x : Nat → α) (e : Nat) (u v : Data) (f : Initial) :=
  ∃ g o, Fits x v g ∧ (o=.L → Large x e u v) ∧
    ∀ δ, δ ≤ u.D → NextTo (state u e δ f) o (state v e δ g)

theorem fits (x : Nat → α) (w : Level x e u) : ∃ f, Fits x u f := by
  rcases w.init with t|t
  · exact ⟨.short,t⟩
  exact ⟨.long,t⟩

theorem valid {f : Initial} (w : Level x e u) (tight : u.W e<u.b) (fit : Fits x u f) :
    ∀ δ, e ≤ u.S + δ → Valid (state u e δ f) := by
  intro δ paid
  obtain ⟨_,_,_,ps⟩ := w.firstPos
  have := ps.lower
  have := ps.size
  have := w.rest
  have := w.pos
  have := w.ord
  have : u.D-δ≤u.W e := by unfold Data.W;omega
  cases f <;> simp only [Fits,state,Valid] at * <;> omega

theorem Step.norm (s : Step x e u v a b n) (w : Level x e u) :
    3*u.W e+n*b+2*u.D<2*(u.a+u.b) ∨ 3*(u.W e+n*b)<2*u.b ∨
    3*(u.W e+n*b)+2*u.D<2*(u.a+u.b+u.g) := by
  have := w.total
  have := w.normal s.q.p s.q.q s.q.ne s.q.dir s.q.quiet
  omega

theorem Step.moved (s : Step x e u v a b n) (w : Level x e u)
    (fail : Failed x u u.g l) (eq : n*b=l) :
    3*u.W e+n*b+u.g+2*u.D<2*(u.a+u.b) ∨ 3*(u.W e+n*b)+u.g<2*u.b := by
  have := w.total
  have := w.fail s.q.p s.q.q s.q.ne s.q.dir s.q.quiet fail (by omega)
  omega

theorem Step.big (s : Step x e u v a b n) (ha : a=u.b) (hb : b=u.a)
    (hn : 0<n) (hs : v.S=u.S) : Large x e u v := by
  subst a b
  exact ⟨n,hn,s,hs⟩
end Five
end
end

/-! ## ConvertShort -/

section
open scoped Classical
noncomputable section
namespace Five
set_option maxHeartbeats 2400000
set_option linter.unusedSectionVars false
variable {α : Type} [Fintype α] {x : Nat → α} {u v : Data} {i j n a b m t k l r s e z g : Nat}
open Cuts
set_option maxHeartbeats 6000000
theorem Step.short (s : Step x e u v a b n) (w : Level x e u) (tight : u.W e<u.b)
    (fit : Fits x u .short) : Link x e u v .short := by
  have ord := w.ord
  have pos := w.pos
  have ra := s.A
  have rb := s.B
  have rd := s.D
  have enough := w.enough
  have ne := s.q.ne
  have co := s.norm w
  have alt : (a=u.a ∧ b=u.b) ∨ (a=u.b ∧ b=u.a) := by
    have := s.q.p
    have := s.q.q
    unfold Data.ok at *; omega
  simp only [Fits] at fit
  cases s.act with
  | pp h y hs hl hg =>
    have ps := w.position s.q.p y
    have cmp := ps.same h
    omega
  | pq h y hs hl hg ext =>
    have ps := w.position s.q.q y
    have mx := ps.mixed (by omega)
    have tr := ps.trim
    have ha : a=u.a := by omega
    have hb : b=u.b := by omega
    have rw0 : v.W e=u.W e+n*b := by unfold Data.W;omega
    by_cases k : n=0
    · have h0 : n*b=0 := by rw [k,Nat.zero_mul]
      refine ⟨.long,.s,hl,(by intro h; cases h),?_⟩
      intro δ cap P hp
      simp only [state,Next] at hp ⊢
      apply Or.inl; refine ⟨?_,?_,?_,?_⟩
      all_goals first | omega | (convert hp using 2 <;> omega)
    have ml := Nat.le_mul_of_pos_left b (show 0<n by omega)
    refine ⟨.long,.S,hl,(by intro h; cases h),?_⟩
    intro δ cap P hp
    simp only [state,Next] at hp ⊢
    apply Or.inr; apply Or.inr; apply Or.inl; refine ⟨n*b,?_,?_,?_,?_,?_,?_,?_⟩
    all_goals omega
  | qp h y hs hl hg =>
    have ps := w.position s.q.p y
    have mx := ps.mixed (by omega)
    have tr := ps.trim
    have ha : a=u.b := by omega
    have hb : b=u.a := by omega
    have rw0 : v.W e=u.W e+n*b := by unfold Data.W;omega
    by_cases k : n=0
    · have h0 : n*b=0 := by rw [k,Nat.zero_mul]
      refine ⟨.long,.l,hl,(by intro h; cases h),?_⟩
      intro δ cap P hp
      simp only [state,Next] at hp ⊢
      apply Or.inr; apply Or.inl; refine ⟨?_,?_,?_,?_⟩
      all_goals first | omega | (convert hp using 2 <;> omega)
    have ml := Nat.le_mul_of_pos_left b (show 0<n by omega)
    refine ⟨.long,.L,hl,(fun _ => s.big ha hb (by omega) hs),?_⟩
    intro δ cap P hp
    simp only [state,Next] at hp ⊢
    apply Or.inr; apply Or.inr; apply Or.inr; apply Or.inl; refine ⟨n*b,?_,?_,?_,?_,?_,?_⟩
    all_goals first | omega | (convert hp using 2 <;> omega)
  | qq h y hs hl hg ext =>
    have ps := w.position s.q.q y
    have cmp := ps.same h
    omega
  | jump h y hs hl hg eq fl =>
    have ps := w.position s.q.q y
    have cmp := ps.same h
    omega
  | move h y hs hl hg eq fl ge four =>
    have ps := w.position s.q.q y
    have mx := ps.mixed (by omega)
    have tr := ps.trim
    have ha : a=u.a := by omega
    have hb : b=u.b := by omega
    have mv := s.moved w fl eq
    have rw0 : v.W e=u.W e+u.g+n*b := by unfold Data.W Data.first at *;omega
    by_cases nok : ¬ u.g+b<u.W e
    · refine ⟨.forced,.u,⟨hl,fun g => nok (four g)⟩,(by intro h; cases h),?_⟩
      intro δ cap P hp
      simp only [state,Next] at hp ⊢
      apply Or.inr; apply Or.inr; apply Or.inr; apply Or.inr; apply Or.inl; refine ⟨?_,?_,?_,?_,?_⟩
      all_goals first | omega | (convert hp using 2 <;> omega)
    · refine ⟨.long,.u,hl,(by intro h; cases h),?_⟩
      intro δ cap P hp
      simp only [state,Next] at hp ⊢
      apply Or.inr; apply Or.inr; apply Or.inr; apply Or.inr; apply Or.inr; refine ⟨?_,?_,?_,?_,?_,?_⟩
      all_goals omega
end Five
end
end

/-! ## ConvertLong -/

section
open scoped Classical
noncomputable section
namespace Five
set_option maxHeartbeats 2400000
set_option linter.unusedSectionVars false
variable {α : Type} [Fintype α] {x : Nat → α} {u v : Data} {i j n a b m t k l r s e z g : Nat}
open Cuts
set_option maxHeartbeats 6000000
theorem Step.long (s : Step x e u v a b n) (w : Level x e u) (tight : u.W e<u.b)
    (fit : Fits x u .long) : Link x e u v .long := by
  have ord := w.ord
  have pos := w.pos
  have ra := s.A
  have rb := s.B
  have rd := s.D
  have enough := w.enough
  have ne := s.q.ne
  have co := s.norm w
  have alt : (a=u.a ∧ b=u.b) ∨ (a=u.b ∧ b=u.a) := by
    have := s.q.p
    have := s.q.q
    unfold Data.ok at *; omega
  simp only [Fits] at fit
  cases s.act with
  | pp h y hs hl hg =>
    have ps := w.position s.q.p y
    have cmp := ps.same h
    have ha : a=u.b := by omega
    have hb : b=u.a := by omega
    have rw0 : v.W e=u.W e+n*b := by unfold Data.W;omega
    by_cases k : n=0
    · have h0 : n*b=0 := by rw [k,Nat.zero_mul]
      refine ⟨.short,.l,hl,(by intro h; cases h),?_⟩
      intro δ cap P hp
      simp only [state,Next] at hp ⊢
      apply Or.inr; apply Or.inr; apply Or.inl; refine ⟨?_,?_⟩
      all_goals first | omega | (convert hp using 2 <;> omega)
    have ml := Nat.le_mul_of_pos_left b (show 0<n by omega)
    refine ⟨.short,.L,hl,(fun _ => s.big ha hb (by omega) hs),?_⟩
    intro δ cap P hp
    simp only [state,Next] at hp ⊢
    apply Or.inr; apply Or.inr; apply Or.inr; apply Or.inr; apply Or.inr; apply Or.inr; apply Or.inl; refine ⟨n*b,?_,?_,?_,?_⟩
    all_goals first | omega | (convert hp using 2 <;> omega)
  | pq h y hs hl hg ext =>
    have ps := w.position s.q.q y
    have mx := ps.mixed (by omega)
    have tr := ps.trim
    have ha : a=u.b := by omega
    have hb : b=u.a := by omega
    have rw0 : v.W e=u.W e+n*b := by unfold Data.W;omega
    by_cases k : n=0
    · have h0 : n*b=0 := by rw [k,Nat.zero_mul]
      refine ⟨.long,.l,hl,(by intro h; cases h),?_⟩
      intro δ cap P hp
      simp only [state,Next] at hp ⊢
      apply Or.inr; apply Or.inl; refine ⟨?_,?_,?_,?_⟩
      all_goals first | omega | (convert hp using 2 <;> omega)
    have ml := Nat.le_mul_of_pos_left b (show 0<n by omega)
    refine ⟨.long,.L,hl,(fun _ => s.big ha hb (by omega) hs),?_⟩
    intro δ cap P hp
    simp only [state,Next] at hp ⊢
    apply Or.inr; apply Or.inr; apply Or.inr; apply Or.inr; apply Or.inr; apply Or.inl; refine ⟨n*b,?_,?_,?_,?_,?_,?_,?_⟩
    all_goals first | omega | (convert hp using 2 <;> omega)
  | qp h y hs hl hg =>
    have ps := w.position s.q.p y
    have mx := ps.mixed (by omega)
    have tr := ps.trim
    have ha : a=u.a := by omega
    have hb : b=u.b := by omega
    have rw0 : v.W e=u.W e+n*b := by unfold Data.W;omega
    by_cases k : n=0
    · have h0 : n*b=0 := by rw [k,Nat.zero_mul]
      refine ⟨.long,.s,hl,(by intro h; cases h),?_⟩
      intro δ cap P hp
      simp only [state,Next] at hp ⊢
      apply Or.inl; refine ⟨?_,?_,?_,?_⟩
      all_goals first | omega | (convert hp using 2 <;> omega)
    have ml := Nat.le_mul_of_pos_left b (show 0<n by omega)
    refine ⟨.long,.S,hl,(by intro h; cases h),?_⟩
    intro δ cap P hp
    simp only [state,Next] at hp ⊢
    apply Or.inr; apply Or.inr; apply Or.inr; apply Or.inl; refine ⟨n*b,?_,?_,?_,?_,?_,?_⟩
    all_goals first | omega | (convert hp using 2 <;> omega)
  | qq h y hs hl hg ext =>
    have ps := w.position s.q.q y
    have cmp := ps.same h
    have ha : a=u.a := by omega
    have hb : b=u.b := by omega
    have rw0 : v.W e=u.W e+n*b := by unfold Data.W;omega
    have k : 0<n := by by_contra hh; rw [show n=0 by omega,Nat.zero_mul] at hg;omega
    have ml := Nat.le_mul_of_pos_left b k
    refine ⟨.long,.S,hl,(by intro h; cases h),?_⟩
    intro δ cap P hp
    simp only [state,Next] at hp ⊢
    apply Or.inr; apply Or.inr; apply Or.inr; apply Or.inr; apply Or.inl; refine ⟨n*b,v.g,?_,?_,?_,?_,?_,?_,?_⟩
    all_goals first | omega | (convert hp using 2 <;> omega)
  | jump h y hs hl hg eq fl =>
    have ps := w.position s.q.q y
    have cmp := ps.same h
    have ha : a=u.a := by omega
    have hb : b=u.b := by omega
    have mv := s.moved w fl eq
    have rw0 : v.W e=u.W e+u.g+n*b := by unfold Data.W Data.first at *;omega
    have per := ps.period
    refine ⟨.long,.j,hl,(by intro h; cases h),?_⟩
    intro δ cap P hp
    simp only [state,Next] at hp ⊢
    apply Or.inr; apply Or.inr; apply Or.inr; apply Or.inr; apply Or.inr; apply Or.inr; apply Or.inr; apply Or.inl; refine ⟨?_,?_,?_,?_⟩
    all_goals first | omega | (convert hp using 2 <;> omega)
  | move h y hs hl hg eq fl ge four =>
    have ps := w.position s.q.q y
    have mx := ps.mixed (by omega)
    have tr := ps.trim
    have ha : a=u.b := by omega
    have hb : b=u.a := by omega
    have mv := s.moved w fl eq
    have rw0 : v.W e=u.W e+u.g+n*b := by unfold Data.W Data.first at *;omega
    by_cases nok : ¬ u.g+b<u.W e
    · refine ⟨.forced,.v,⟨hl,fun g => nok (four g)⟩,(by intro h; cases h),?_⟩
      intro δ cap P hp
      simp only [state,Next] at hp ⊢
      apply Or.inr; apply Or.inr; apply Or.inr; apply Or.inr; apply Or.inr; apply Or.inr; apply Or.inr; apply Or.inr; apply Or.inl; refine ⟨?_,?_,?_,?_,?_⟩
      all_goals first | omega | (convert hp using 2 <;> omega)
    · refine ⟨.long,.v,hl,(by intro h; cases h),?_⟩
      intro δ cap P hp
      simp only [state,Next] at hp ⊢
      apply Or.inr; apply Or.inr; apply Or.inr; apply Or.inr; apply Or.inr; apply Or.inr; apply Or.inr; apply Or.inr; apply Or.inr; refine ⟨?_,?_,?_,?_,?_,?_⟩
      all_goals omega
end Five
end
end

/-! ## ConvertForced -/

section
open scoped Classical
noncomputable section
namespace Five
set_option maxHeartbeats 2400000
set_option linter.unusedSectionVars false
variable {α : Type} [Fintype α] {x : Nat → α} {u v : Data} {i j n a b m t k l r s e z g : Nat}
open Cuts
set_option maxHeartbeats 6000000
theorem Step.forced (s : Step x e u v a b n) (w : Level x e u) (_tight : u.W e<u.b)
    (fit : Fits x u .forced) : Link x e u v .forced := by
  have ord := w.ord
  have pos := w.pos
  have ra := s.A
  have rb := s.B
  have rd := s.D
  have enough := w.enough
  have ne := s.q.ne
  have co := s.norm w
  have alt : (a=u.a ∧ b=u.b) ∨ (a=u.b ∧ b=u.a) := by
    have := s.q.p
    have := s.q.q
    unfold Data.ok at *; omega
  simp only [Fits] at fit
  cases s.act with
  | pp h y hs hl hg =>
    have ps := w.position s.q.p y
    have cmp := ps.same h
    exact (fit.2 (by rw [← fit.1, h]; exact y)).elim
  | pq h y hs hl hg ext =>
    have ps := w.position s.q.q y
    have mx := ps.mixed (by omega)
    have tr := ps.trim
    have ha : a=u.b := by omega
    have hb : b=u.a := by omega
    have rw0 : v.W e=u.W e+n*b := by unfold Data.W;omega
    by_cases k : n=0
    · have h0 : n*b=0 := by rw [k,Nat.zero_mul]
      refine ⟨.long,.l,hl,(by intro h; cases h),?_⟩
      intro δ cap P hp
      simp only [state,Next] at hp ⊢
      apply Or.inr; apply Or.inl; refine ⟨?_,?_,?_,?_⟩
      all_goals first | omega | (convert hp using 2 <;> omega)
    have ml := Nat.le_mul_of_pos_left b (show 0<n by omega)
    refine ⟨.long,.L,hl,(fun _ => s.big ha hb (by omega) hs),?_⟩
    intro δ cap P hp
    simp only [state,Next] at hp ⊢
    apply Or.inr; apply Or.inr; apply Or.inr; apply Or.inl; refine ⟨n*b,?_,?_,?_,?_,?_,?_,?_⟩
    all_goals first | omega | (convert hp using 2 <;> omega)
  | qp h y hs hl hg =>
    have ps := w.position s.q.p y
    have mx := ps.mixed (by omega)
    have tr := ps.trim
    have ha : a=u.a := by omega
    have hb : b=u.b := by omega
    have rw0 : v.W e=u.W e+n*b := by unfold Data.W;omega
    by_cases k : n=0
    · have h0 : n*b=0 := by rw [k,Nat.zero_mul]
      refine ⟨.long,.s,hl,(by intro h; cases h),?_⟩
      intro δ cap P hp
      simp only [state,Next] at hp ⊢
      apply Or.inl; refine ⟨?_,?_,?_,?_⟩
      all_goals first | omega | (convert hp using 2 <;> omega)
    have ml := Nat.le_mul_of_pos_left b (show 0<n by omega)
    refine ⟨.long,.S,hl,(by intro h; cases h),?_⟩
    intro δ cap P hp
    simp only [state,Next] at hp ⊢
    apply Or.inr; apply Or.inr; apply Or.inl; refine ⟨n*b,?_,?_,?_,?_,?_,?_⟩
    all_goals first | omega | (convert hp using 2 <;> omega)
  | qq h y hs hl hg ext =>
    have ps := w.position s.q.q y
    have cmp := ps.same h
    exact (fit.2 (by rw [← fit.1, h]; exact y)).elim
  | jump h y hs hl hg eq fl =>
    have ps := w.position s.q.q y
    have cmp := ps.same h
    exact (fit.2 (by rw [← fit.1, h]; exact y)).elim
  | move h y hs hl hg eq fl ge four =>
    have ps := w.position s.q.q y
    have mx := ps.mixed (by omega)
    have tr := ps.trim
    have ha : a=u.b := by omega
    have hb : b=u.a := by omega
    have mv := s.moved w fl eq
    have rw0 : v.W e=u.W e+u.g+n*b := by unfold Data.W Data.first at *;omega
    by_cases nok : ¬ u.g+b<u.W e
    · refine ⟨.forced,.v,⟨hl,fun g => nok (four g)⟩,(by intro h; cases h),?_⟩
      intro δ cap P hp
      simp only [state,Next] at hp ⊢
      apply Or.inr; apply Or.inr; apply Or.inr; apply Or.inr; apply Or.inl; refine ⟨?_,?_,?_,?_,?_⟩
      all_goals first | omega | (convert hp using 2 <;> omega)
    · refine ⟨.long,.v,hl,(by intro h; cases h),?_⟩
      intro δ cap P hp
      simp only [state,Next] at hp ⊢
      apply Or.inr; apply Or.inr; apply Or.inr; apply Or.inr; apply Or.inr; refine ⟨?_,?_,?_,?_,?_,?_⟩
      all_goals omega
end Five
end
end
