module

public import FiveThirds.Observation
public import Mathlib.Data.Finset.Card
public import Mathlib.Data.Fintype.Pi
public import Mathlib.Data.Finset.Range

@[expose] public section

/-! ## Factors -/

section
noncomputable section
open Finset
open scoped Classical
namespace Five
set_option linter.unusedSectionVars false
set_option maxHeartbeats 1000000
variable {α : Type} [Fintype α]

abbrev Block (α : Type) (n : Nat) := Fin n → α

def block (x : Nat → α) (n i : Nat) : Block α n := fun k => x (i+k.val)
def Alive (x : Nat → α) (n : Nat) (b : Block α n) := Often (fun i => block x n i = b)

def factors (x : Nat → α) (n : Nat) : Finset (Block α n) :=
  univ.filter (fun b => ∃ i, block x n i = b)
def recurring (x : Nat → α) (n : Nat) : Finset (Block α n) :=
  univ.filter (Alive x n)
def p (x : Nat → α) (n : Nat) := (factors x n).card
def pR (x : Nat → α) (n : Nat) := (recurring x n).card

/-- limsup p(n)/n ≥ 5/3, expressed by testing against every rational
slope strictly below 5/3. This also covers an infinite upper limit. -/
def FiveThirds (x : Nat → α) :=
  ∀ a b : Nat, 3*a < 5*b → ∀ N : Nat, ∃ n, N < n ∧ a*n < b*p x n

/-- An eventual constant upper bound for 3 p(n) − 5 n.
This includes the boundary case in which the ratio tends to 5/3. -/
def Ceiling (x : Nat → α) :=
  ∃ B N : Nat, ∀ n, N ≤ n → 3*p x n < 5*n+B

def Costs (x : Nat → α) :=
  ∀ K : Nat, ∃ N, ∀ n, N ≤ n → 3*p x n + K < 5*n

variable {x : Nat → α} {n i j : Nat}

theorem costs (bad : ¬ FiveThirds x) : Costs x := by
  unfold FiveThirds at bad
  simp only [not_forall,not_exists,not_and,not_lt] at bad
  obtain ⟨a,b,lt,N,upper⟩ := bad
  intro K
  refine ⟨N+b*K+1,?_⟩
  intro n hn
  have t := Nat.mul_le_mul_right n lt
  rw [Nat.succ_mul] at t
  have h := Nat.mul_le_mul_left 3 (upper n (by omega))
  rw [← Nat.mul_assoc,← Nat.mul_assoc] at h
  apply Nat.lt_of_mul_lt_mul_left (a := b)
  rw [Nat.mul_add, ← Nat.mul_assoc b 3,Nat.mul_comm b 3,
    ← Nat.mul_assoc b 5,Nat.mul_comm b 5]
  omega

theorem Costs.ceiling (h : Costs x) : Ceiling x := by
  obtain ⟨N,q⟩ := h 0
  exact ⟨0,N,q⟩

theorem block_eq : block x n i = block x n j ↔ Same x i j n :=
  ⟨fun h k hk => congrFun h ⟨k,hk⟩, fun h => funext fun k => h k k.isLt⟩

theorem Same.part {u v m : Nat} (e : Same x i j n)
    (it : u = i + v) (le : m + v ≤ n) : Same x u (j+v) m := by
  intro k hk
  rw [it,Nat.add_assoc,Nat.add_assoc]
  exact e _ (by omega)

@[simp] theorem occurs (b : Block α n) :
    b ∈ factors x n ↔ ∃ i, block x n i = b := by simp [factors]

@[simp] theorem recurs (b : Block α n) :
    b ∈ recurring x n ↔ Alive x n b := by simp [recurring]

theorem aliveOccurs {b : Block α n} (h : Alive x n b) : b ∈ factors x n := by
  obtain ⟨i,_,e⟩ := h 0
  exact (occurs _).2 ⟨i,e⟩

theorem recurrent_le (x : Nat → α) (n : Nat) : pR x n ≤ p x n :=
  card_le_card fun _ h => aliveOccurs ((recurs _).1 h)

theorem late (x : Nat → α) (n : Nat) :
    ∃ S, ∀ j, S ≤ j → Alive x n (block x n j) := by
  have aux (s : Finset (Block α n)) :
      ∃ S, ∀ j, S ≤ j → block x n j ∈ s → Alive x n (block x n j) := by
    induction s using Finset.induction_on with
    | empty => exact ⟨0,by simp⟩
    | @insert b s _ ih =>
      obtain ⟨S,hS⟩ := ih
      by_cases h : Alive x n b
      · refine ⟨S,fun j hj e => ?_⟩
        rcases mem_insert.mp e with e|e
        · rwa [e]
        exact hS j hj e
      · unfold Alive Often at h
        simp only [not_forall,not_exists,not_and] at h
        obtain ⟨T,hT⟩ := h
        refine ⟨S+T,fun j hj e => hS j (by omega) ?_⟩
        exact (mem_insert.mp e).resolve_left (hT j (by omega))
  simpa using aux univ

def front (b : Block α (n+1)) : Block α n := fun j => b j.castSucc
def back (b : Block α (n+1)) : Block α n := fun j => b j.succ

def Split {β γ : Type} (A : Finset β) (f : β → γ) (b : γ) :=
  ∃ u ∈ A, ∃ v ∈ A, f u = b ∧ f v = b ∧ u ≠ v

def branches {β γ : Type} [Fintype γ] (A : Finset β) (f : β → γ) : Finset γ :=
  univ.filter (Split A f)

theorem branch_count {β γ : Type} [Fintype γ] [DecidableEq γ] (A : Finset β) (f : β → γ) :
    (A.image f).card + (branches A f).card ≤ A.card := by
  induction A using Finset.induction_on with
  | empty => simp [branches,Split]
  | @insert a s ha ih =>
    have inc : branches (insert a s) f ⊆ insert (f a) (branches s f) := by
      intro b hb
      obtain ⟨_,u,hu,v,hv,h1,h2,h3⟩ := mem_filter.mp hb
      by_cases e : b = f a
      · exact mem_insert.mpr (.inl e)
      refine mem_insert.mpr (.inr (mem_filter.mpr ⟨mem_univ _,u,?_,v,?_,h1,h2,h3⟩))
      · exact (mem_insert.mp hu).resolve_left (fun he => e (h1.symm.trans (congrArg f he)))
      · exact (mem_insert.mp hv).resolve_left (fun he => e (h2.symm.trans (congrArg f he)))
    rw [image_insert,card_insert_of_notMem ha]
    by_cases has : f a ∈ s.image f
    · rw [insert_eq_of_mem has]
      have t := card_le_card inc
      have := card_insert_le (f a) (branches s f)
      omega
    have sub : branches (insert a s) f ⊆ branches s f := by
      intro b hb
      rcases mem_insert.mp (inc hb) with e|e
      · obtain ⟨_,u,hu,v,hv,h1,h2,h3⟩ := mem_filter.mp hb
        have ueq := (mem_insert.mp hu).resolve_right (fun m => has (mem_image.mpr ⟨u,m,h1.trans e⟩))
        have veq := (mem_insert.mp hv).resolve_right (fun m => has (mem_image.mpr ⟨v,m,h2.trans e⟩))
        exact (h3 (ueq.trans veq.symm)).elim
      · exact e
    rw [card_insert_of_notMem has]
    have := card_le_card sub
    omega
end Five
end
end

/-! ## Branch -/

section
noncomputable section
open Finset
open scoped Classical
namespace Five
set_option linter.unusedSectionVars false
set_option maxHeartbeats 1000000
variable {α : Type} [Fintype α] {x : Nat → α} {n i j m : Nat}
abbrev R (x : Nat → α) (n : Nat) := branches (recurring x (n+1)) front
abbrev A (x : Nat → α) (n : Nat) := branches (factors x (n+1)) front

theorem trim (h : Alive x n (block x n i)) (v : Nat) (le : m+v ≤ n) :
    Alive x m (block x m (i+v)) := by
  intro l
  obtain ⟨j,hj,e⟩ := h l
  exact ⟨j+v,by omega,block_eq.mpr ((block_eq.mp e).part rfl le)⟩

@[simp] theorem firstBlock : front (block x (n+1) i) = block x n i := rfl
@[simp] theorem lastBlock : back (block x (n+1) i) = block x n (i+1) := by
  funext k
  simp [block,back,Nat.add_assoc,Nat.add_comm 1]

theorem recFront (x : Nat → α) (n : Nat) :
    (recurring x (n+1)).image front = recurring x n := by
  ext b
  rw [mem_image, recurs]
  constructor
  · rintro ⟨a,ha,rfl⟩ N
    obtain ⟨i,hi,he⟩ := (recurs _).mp ha N
    exact ⟨i,hi,congrArg front he⟩
  · intro h
    obtain ⟨S,hS⟩ := late x (n+1)
    obtain ⟨i,hi,he⟩ := h S
    exact ⟨_, (recurs _).mpr (hS i hi),he⟩

theorem recBack (x : Nat → α) (n : Nat) :
    (recurring x (n+1)).image back = recurring x n := by
  ext b
  rw [mem_image, recurs]
  constructor
  · rintro ⟨a,ha,rfl⟩ N
    obtain ⟨i,hi,he⟩ := (recurs _).mp ha N
    exact ⟨i+1, by omega, lastBlock.symm.trans (congrArg back he)⟩
  · intro h
    obtain ⟨S,hS⟩ := late x (n+1)
    obtain ⟨i,hi,he⟩ := h (S+1)
    refine ⟨_,(recurs _).mpr (hS (i-1) (by omega)),?_⟩
    rw [lastBlock, Nat.sub_add_cancel (by omega),he]

theorem allFront (x : Nat → α) (n : Nat) :
    (factors x (n+1)).image front = factors x n := by
  ext b
  rw [mem_image,occurs]
  constructor
  · rintro ⟨a,ha,rfl⟩
    obtain ⟨i,rfl⟩ := (occurs _).mp ha
    exact ⟨i,rfl⟩
  · rintro ⟨i,rfl⟩
    exact ⟨_,(occurs _).mpr ⟨i,rfl⟩,rfl⟩

theorem recCost (x : Nat → α) (n : Nat) :
    pR x n + (R x n).card ≤ pR x (n+1) := by
  have h := branch_count (recurring x (n+1)) front
  erw [recFront x n] at h
  exact h
theorem allCost (x : Nat → α) (n : Nat) :
    p x n + (A x n).card ≤ p x (n+1) := by
  have h := branch_count (factors x (n+1)) front
  erw [allFront x n] at h
  exact h
theorem rsub (x : Nat → α) (n : Nat) : R x n ⊆ A x n := by
  intro b hb
  obtain ⟨_,u,hu,v,hv,h1,h2,h3⟩ := mem_filter.mp hb
  exact mem_filter.mpr ⟨mem_univ _,u,aliveOccurs ((recurs _).mp hu),v,
    aliveOccurs ((recurs _).mp hv),h1,h2,h3⟩

theorem delayedApart (e : Delayed x) (h : i < j) :
    ∃ m, ¬ Same x i j m := by
  obtain ⟨N,u⟩ := e (j+1)
  exact ⟨N,fun t => by have := u N i j (by omega) h t; omega⟩

theorem collision (x : Nat → α) (n S : Nat) :
    ∃ i j, S ≤ i ∧ i < j ∧ Same x i j n := by
  apply Classical.byContradiction
  intro h
  let r := range (p x n + 1)
  have sub : r.image (fun i => block x n (S+i)) ⊆ factors x n := by
    intro b hb
    obtain ⟨i,_,rfl⟩ := mem_image.mp hb
    exact (occurs _).2 ⟨S+i,rfl⟩
  have inj : Set.InjOn (fun i => block x n (S+i)) (↑r : Set Nat) := by
    intro i _ j _ e
    rcases Nat.lt_trichotomy i j with l|l|l
    · exact (h ⟨_,_,Nat.le_add_right S i,by exact Nat.add_lt_add_left l S, block_eq.mp e⟩).elim
    · exact l
    · exact (h ⟨_,_,Nat.le_add_right S j,by exact Nat.add_lt_add_left l S,block_eq.mp e.symm⟩).elim
  have t := card_le_card sub
  rw [card_image_of_injOn inj,card_range] at t
  exact Nat.not_succ_le_self (p x n) t

theorem branchLate (del : Delayed x) (n S : Nat) :
    ∃ i j, S ≤ i ∧ i < j ∧ Same x i j n ∧ x (i+n) ≠ x (j+n) := by
  obtain ⟨i,j,hi,hj,s⟩ := collision x n S
  obtain ⟨m,ne⟩ := delayedApart del hj
  apply Classical.byContradiction
  intro h
  have aux (t : Nat) : Same x i j (n+t) := by
    induction t with
    | zero => exact s
    | succ t ih =>
      intro k hk
      by_cases eq : k=n+t
      · subst k
        rw [Nat.add_comm n t,← Nat.add_assoc,← Nat.add_assoc]
        exact Classical.byContradiction fun bad =>
          h ⟨i+t,j+t,by omega,by omega,ih.part rfl (by omega),bad⟩
      · exact ih _ (by omega)
  exact ne fun k hk => aux m k (by omega)

theorem rightSpecial (a : Alive x (n+1) (block x (n+1) i))
    (b : Alive x (n+1) (block x (n+1) j)) (eq : Same x i j n)
    (ne : x (i+n) ≠ x (j+n)) : block x n i ∈ R x n := by
  refine mem_filter.mpr ⟨mem_univ _,_,(recurs _).2 a,_,(recurs _).2 b,
    rfl,(block_eq.mpr eq).symm,fun hu => ne ?_⟩
  exact block_eq.mp hu n (by omega)

theorem hasBranch (del : Delayed x) (n : Nat) : 0 < (R x n).card := by
  obtain ⟨S,hS⟩ := late x (n+1)
  obtain ⟨i,j,hi,hj,eq,ne⟩ := branchLate del n S
  exact card_pos.mpr ⟨_,rightSpecial (hS i hi) (hS j (by omega)) eq ne⟩

theorem increments (del : Delayed x) (n : Nat) : pR x n < pR x (n+1) := by
  have := recCost x n
  have := hasBranch del n
  omega

theorem oneInc (low : Ceiling x) (del : Delayed x) (l : Nat) :
    ∃ n, l ≤ n ∧ p x (n+1) = p x n + 1 := by
  obtain ⟨B,N,hn⟩ := low
  let M := N+l
  apply Classical.byContradiction
  intro h
  have inc (k : Nat) : 2*k ≤ p x (M+k) := by
    induction k with
    | zero => omega
    | succ k ih =>
      have a := hasBranch del (M+k)
      have b := card_le_card (rsub x (M+k))
      have c := allCost x (M+k)
      have t : p x (M+k+1) ≠ p x (M+k)+1 := fun eq => h ⟨_,by unfold M; omega,eq⟩
      rw [← Nat.add_assoc]
      omega
  have := inc (6*M+B+1)
  have := hn (M+(6*M+B+1)) (by unfold M; omega)
  omega
end Five
end
end

/-! ## Unique -/

section
noncomputable section
open Finset
open scoped Classical
namespace Five
set_option maxHeartbeats 1500000
set_option linter.unusedSectionVars false

theorem eraseSame {β γ : Type} [DecidableEq β] [DecidableEq γ] {f : β → γ}
    {s : Finset β} {a b : β} (hb : b ∈ s) (ne : b ≠ a) (eq : f a = f b) :
    (s.erase a).image f = s.image f := by
  ext t
  constructor
  · exact fun h => image_mono f (erase_subset _ _) h
  · intro h
    obtain ⟨u,hu,rfl⟩ := mem_image.mp h
    by_cases e : u=a
    · subst u; exact mem_image.mpr ⟨_,mem_erase.mpr ⟨ne,hb⟩,eq.symm⟩
    exact mem_image.mpr ⟨u,mem_erase.mpr ⟨e,hu⟩,rfl⟩

variable {α : Type} [Fintype α] {x : Nat → α} {n i j m : Nat}
def Inc (x : Nat → α) (n : Nat) := p x (n+1) = p x n + 1
def Diverge (x : Nat → α) (n i j : Nat) :=
  Same x i j n ∧ x (i+n) ≠ x (j+n)

theorem Diverge.ne (s : Diverge x n i j) : block x (n+1) i ≠ block x (n+1) j :=
  fun h => s.2 (block_eq.mp h n (by omega))

theorem Diverge.symm (s : Diverge x n i j) : Diverge x n j i :=
  ⟨fun k hk => (s.1 k hk).symm,Ne.symm s.2⟩

theorem found (x : Nat → α) (n i : Nat) : block x n i ∈ factors x n :=
  (occurs _).2 ⟨i,rfl⟩

theorem Inc.single (h : Inc x n) (e : Diverge x n i j) {r s}
    (d : Diverge x n r s) :
    block x (n+1) r = block x (n+1) i ∨ block x (n+1) s = block x (n+1) i := by
  let F := factors x (n+1)
  have eq := eraseSame (f := front) (found x (n+1) j) e.symm.ne
    (a := block x (n+1) i) (block_eq.mpr e.1)
  rw [allFront] at eq
  have hc : (F.erase (block x (n+1) i)).card = (factors x n).card := by
    rw [card_erase_of_mem (found _ _ _)]
    unfold Inc p at h
    omega
  have inj := card_image_iff.mp (eq ▸ hc.symm :
    ((F.erase (block x (n+1) i)).image front).card = (F.erase (block x (n+1) i)).card)
  by_cases w : block x (n+1) r = block x (n+1) i
  · exact .inl w
  right
  apply Classical.byContradiction
  intro z
  apply d.ne
  exact inj (mem_erase.mpr ⟨w,found _ _ _⟩) (mem_erase.mpr ⟨z,found _ _ _⟩) (block_eq.mpr d.1)

theorem Inc.both (h : Inc x n) (e : Diverge x n i j) {r s}
    (d : Diverge x n r s) :
    block x (n+1) r = block x (n+1) i ∨ block x (n+1) r = block x (n+1) j :=
  h.single d e |>.imp Eq.symm Eq.symm

theorem Inc.common (h : Inc x n) (e : Diverge x n i j) {r s}
    (d : Diverge x n r s) : block x n r = block x n i := by
  rcases h.both e d with a|a
  · exact congrArg front a
  · exact (congrArg front a).trans (block_eq.mpr e.1).symm

theorem Inc.alive (h : Inc x n) (del : Delayed x) (d : Diverge x n i j) :
    Alive x (n+1) (block x (n+1) i) := by
  intro N
  obtain ⟨a,b,ha,hb,s,t⟩ := branchLate del n N
  rcases h.single d (show Diverge x n a b from ⟨s,t⟩) with e|e
  · exact ⟨a,ha,e⟩
  · exact ⟨b,by omega,e⟩

theorem Inc.cont (h : Inc x n) (del : Delayed x)
    (a : Alive x n (block x n i)) : Alive x (n+1) (block x (n+1) i) := by
  intro N
  obtain ⟨j,hj,he⟩ := a N
  by_cases e : x (i+n) = x (j+n)
  · refine ⟨j,hj,block_eq.mpr ?_⟩
    intro k hk
    rcases Nat.eq_or_lt_of_le (by omega : k ≤ n) with rfl|l
    · exact e.symm
    exact block_eq.mp he k l
  exact h.alive del ⟨block_eq.mp he.symm,e⟩ N

theorem Inc.persist (h : Inc x n) (del : Delayed x)
    (a : Alive x n (block x n i)) (le : i ≤ j) : Alive x n (block x n j) := by
  induction j,le using Nat.le_induction with
  | base => exact a
  | succ j _ ih => exact trim (h.cont del ih) 1 (by omega)

theorem eventuallyDiverge (del : Delayed x) (lt : i < j) (eq : Same x i j n) :
    ∃ k, Diverge x n (i+k) (j+k) := by
  obtain ⟨m,ne⟩ := delayedApart del lt
  apply Classical.byContradiction
  intro h
  have ex (l : Nat) : Same x i j (n+l) := by
    induction l with
    | zero => exact eq
    | succ l ih =>
      intro r hr
      by_cases er : r=n+l
      · subst r
        rw [Nat.add_comm n l,← Nat.add_assoc,← Nat.add_assoc]
        exact Classical.byContradiction fun bad => h ⟨l,ih.part rfl (by omega),bad⟩
      exact ih r (by omega)
  exact ne fun k hk => ex m k (by omega)

theorem Inc.repeatAlive (h : Inc x n) (del : Delayed x) (lt : i < j) (eq : Same x i j n) :
    Alive x n (block x n i) := by
  -- The later visit reaches the recurrent tail no later than the first.
  have backprop (l : Nat) (match0 : Same x i j (n+l))
      (r : Alive x n (block x n (i+l))) : Alive x n (block x n i) := by
    induction l using Nat.strong_induction_on with
    | h l ih =>
      by_cases le : i+l ≤ j
      · have t := h.persist del r le
        rwa [block_eq.mpr eq]
      have t := h.persist del r (show i+l ≤ j+(l-1) by omega)
      rw [← block_eq.mpr (match0.part (u := i+(l-1)) (v := l-1) (m := n) rfl (by omega))] at t
      exact ih (l-1) (by omega) (fun k hk => match0 k (by omega)) t
  let k0 := Nat.find (eventuallyDiverge del lt eq)
  have dk : Diverge x n (i+k0) (j+k0) := Nat.find_spec (eventuallyDiverge del lt eq)
  apply backprop k0 _ (trim (h.alive del dk) 0 (by omega))
  suffices ∀ l, l ≤ k0 → Same x i j (n+l) from this k0 (by omega)
  intro l
  induction l with
  | zero => exact fun _ => eq
  | succ l ih =>
    intro hl r hr
    have a := ih (by omega)
    by_cases er : r=n+l
    · subst r
      rw [Nat.add_comm n l,← Nat.add_assoc,← Nat.add_assoc]
      exact Classical.byContradiction fun bad => Nat.find_min (eventuallyDiverge del lt eq)
        (show l < k0 by omega) ⟨a.part rfl (by omega),bad⟩
    exact a r (by omega)

end Five
end
end

/-! ## Bispecial -/

section
noncomputable section
open Finset
open scoped Classical
namespace Five
set_option maxHeartbeats 1200000
set_option linter.unusedSectionVars false
variable {α : Type} [Fintype α] {x : Nat → α} {n i j m : Nat}

structure LeftPair (x : Nat → α) (n i j : Nat) : Prop where
  lt : i < j
  first : Alive x (n+1) (block x (n+1) i)
  last : Alive x (n+1) (block x (n+1) j)
  ne : x i ≠ x j
  eq : Same x (i+1) (j+1) n

def Bi (x : Nat → α) (n : Nat) :=
  ∃ i j r s, LeftPair x n i j ∧ Diverge x n r s ∧ block x n (i+1) = block x n r

theorem leftPair (del : Delayed x) (n : Nat) : ∃ i j, LeftPair x n i j := by
  have coll : ¬ Set.InjOn back (↑(recurring x (n+1)) : Set (Block α (n+1))) := by
    intro inj
    have e := card_image_of_injOn inj
    rw [recBack] at e
    exact (Nat.ne_of_lt (increments del n)) e
  unfold Set.InjOn at coll
  simp only [not_forall,mem_coe] at coll
  obtain ⟨u,hu,v,hv,e,ne⟩ := coll
  obtain ⟨i,_,rfl⟩ := (recurs _).mp hu 0
  obtain ⟨j,hj,rfl⟩ := (recurs _).mp hv (i+1)
  rw [lastBlock,lastBlock] at e
  refine ⟨i,j,by omega,(recurs _).mp hu,(recurs _).mp hv,?_,block_eq.mp e⟩
  intro f
  apply ne
  apply block_eq.mpr
  rintro (_|k) hk
  · exact f
  · rw [show i+k.succ=i+1+k by omega,show j+k.succ=j+1+k by omega]
    exact block_eq.mp e _ (by omega)

theorem divergentAlive (h : Inc x n) (del : Delayed x)
    (s : Diverge x (n+1) i j) : Alive x (n+1) (block x (n+1) i) := by
  apply h.cont del
  have e : Same x i j n := fun k hk => s.1 k (by omega)
  rcases Nat.lt_trichotomy i j with l|l|l
  · exact h.repeatAlive del l e
  · subst j; exact (s.2 rfl).elim
  rw [block_eq.mpr e]
  exact h.repeatAlive del l (block_eq.mp (block_eq.mpr e).symm)

theorem dropD (s : Diverge x (n+1) i j) : Diverge x n (i+1) (j+1) := by
  refine ⟨s.1.part rfl (by omega),?_⟩
  rw [show i+1+n=i+(n+1) by omega,show j+1+n=j+(n+1) by omega]
  exact s.2

theorem Inc.raise (h : Inc x n) (del : Delayed x) (no : ¬ Bi x n) : Inc x (n+1) := by
  obtain ⟨i,j,_,_,eq,neq⟩ := branchLate del (n+1) 0
  have d : Diverge x (n+1) i j := ⟨eq,neq⟩
  have common {a b r s} (u : Diverge x (n+1) a b) (v : Diverge x (n+1) r s) :
      x a = x r := by
    have E := h.common (dropD v) (dropD u)
    apply Classical.byContradiction
    intro bad
    rcases Nat.lt_trichotomy a r with l|l|l
    · exact no ⟨a,r,_,_,⟨l,divergentAlive h del u,divergentAlive h del v,bad,block_eq.mp E⟩,dropD u,rfl⟩
    · exact bad (congrArg x l)
    exact no ⟨r,a,_,_,⟨l,divergentAlive h del v,divergentAlive h del u,Ne.symm bad,
      block_eq.mp E.symm⟩,dropD v,rfl⟩
  have every {r s} (v : Diverge x (n+1) r s) :
      block x (n+2) r = block x (n+2) i ∨ block x (n+2) s = block x (n+2) i := by
    have glue {k} (e : block x (n+1) (k+1) = block x (n+1) (i+1)) (a : x k = x i) :
        block x (n+2) k = block x (n+2) i := by
      apply block_eq.mpr
      rintro (_|l) hl
      · exact a
      rw [show k+l.succ=k+1+l by omega,show i+l.succ=i+1+l by omega]
      exact block_eq.mp e _ (by omega)
    exact (h.single (dropD d) (dropD v)).imp (fun e => glue e (common v d))
      (fun e => glue e (common v.symm d))
  have erase := eraseSame (f := front) (found x (n+2) j) d.symm.ne
    (a := block x (n+2) i) (block_eq.mpr d.1)
  rw [allFront] at erase
  have inj : Set.InjOn front (↑((factors x (n+2)).erase (block x (n+2) i)) :
      Set (Block α (n+2))) := by
    intro a ha b hb e
    obtain ⟨na,ha⟩ := mem_erase.mp ha
    obtain ⟨nb,hb⟩ := mem_erase.mp hb
    obtain ⟨r,rfl⟩ := (occurs _).mp ha
    obtain ⟨s,rfl⟩ := (occurs _).mp hb
    have f : Same x r s (n+1) := block_eq.mp e
    apply block_eq.mpr
    intro k hk
    by_cases z : k=n+1
    · subst k
      exact Classical.byContradiction (fun l => nb ((every ⟨f,l⟩).resolve_left na))
    exact f k (by omega)
  have t := card_image_of_injOn inj
  rw [erase,card_erase_of_mem (found _ _ _)] at t
  have pos := card_pos.mpr (show (factors x (n+2)).Nonempty from ⟨_,found _ _ 0⟩)
  change (factors x (n+2)).card = (factors x (n+1)).card + 1
  omega

theorem bispecial (low : Ceiling x) (del : Delayed x) (N : Nat) :
    ∃ n, N ≤ n ∧ Inc x n ∧ Bi x n := by
  obtain ⟨n,l,inc⟩ := oneInc low del N
  obtain ⟨i,j,pair⟩ := leftPair del n
  obtain ⟨k,bad⟩ := delayedApart del (Nat.add_lt_add_right pair.lt 1)
  apply Classical.byContradiction
  intro h
  have up (m : Nat) : Inc x (n+m) ∧ LeftPair x (n+m) i j := by
    induction m with
    | zero => exact ⟨inc,pair⟩
    | succ m ih =>
      have no : ¬ Bi x (n+m) := fun a => h ⟨_,by omega,ih.1,a⟩
      have t := ih.1.raise del no
      refine ⟨t,ih.2.lt,t.cont del ih.2.first,t.cont del ih.2.last,ih.2.ne,?_⟩
      intro r hr
      by_cases e : r = n+m
      · subst r
        exact Classical.byContradiction fun a => no ⟨i,j,i+1,j+1,ih.2,⟨ih.2.eq,a⟩,rfl⟩
      exact ih.2.eq r (by omega)
  exact bad fun r hr => (up k).2.eq _ (by omega)
end Five
end
end
