module

public import FiveThirds.Factors
public import FiveThirds.Position

@[expose] public section

/-! ## Returns -/

section
noncomputable section
open Finset
open scoped Classical
namespace Five
set_option maxHeartbeats 1500000
set_option linter.unusedSectionVars false
variable {α : Type} [Fintype α] {x : Nat → α} {i j n m a b k l r s : Nat}

theorem Same.refl (x : Nat → α) (i n : Nat) : Same x i i n := fun _ _ => rfl
theorem Same.symm (e : Same x i j n) : Same x j i n := fun _ h => (e _ h).symm
theorem Same.trans (e : Same x i j n) (t : Same x j k n) : Same x i k n :=
  fun _ h => (e _ h).trans (t _ h)
theorem Same.take (e : Same x i j n) (h : m ≤ n) : Same x i j m :=
  fun _ l => e _ (by omega)
theorem Same.skip (e : Same x i j n) (k : Nat) (h : k+m ≤ n) :
    Same x (i+k) (j+k) m := e.part rfl (by omega)
theorem Same.join (e : Same x i j n) (t : Same x (i+n) (j+n) m) :
    Same x i j (n+m) := by
  intro l h
  by_cases z : l<n
  · exact e l z
  have u := t (l-n) (by omega)
  rwa [Nat.add_assoc,Nat.add_assoc,Nat.add_sub_cancel' (by omega)] at u

theorem addSame (e : Same x i j n) (h : x (i+n) = x (j+n)) : Same x i j (n+1) := by
  intro l hl
  by_cases z : l=n
  · rwa [z]
  exact e l (by omega)

theorem extendSame (e : Same x (i+1) (j+1) n) (h : x i = x j) : Same x i j (n+1) := by
  rintro (_|l) hl
  · exact h
  rw [show i+l.succ=i+1+l by omega,show j+l.succ=j+1+l by omega]
  exact e l (by omega)

structure Loop (x : Nat → α) (n i a : Nat) : Prop where
  pos : 0 < a
  close : Same x i (i+a) n
  gap : ∀ k, 0 < k → k < a → ¬ Same x i (i+k) n

theorem loopAt (h : Alive x n (block x n i)) : ∃ a, Loop x n i a := by
  have u : ∃ a, 0 < a ∧ Same x i (i+a) n := by
    obtain ⟨j,hj,e⟩ := h (i+1)
    exact ⟨j-i,by omega,by rw [Nat.add_sub_cancel' (by omega)]; exact block_eq.mp e.symm⟩
  obtain ⟨p,e⟩ := Nat.find_spec u
  exact ⟨_,p,e,fun k hk hka g => Nat.find_min u hka ⟨hk,g⟩⟩

theorem Inc.nextEq (h : Inc x n) (d : Diverge x n r s)
    (ne : ¬ Same x r i n) (same : Same x i j n) : Same x (i+1) (j+1) n := by
  have t : x (i+n) = x (j+n) := Classical.byContradiction fun e =>
    ne (block_eq.mp (h.common ⟨same,e⟩ d))
  exact (addSame same t).skip 1 (by omega)

theorem Loop.walk (g : Loop x n i a) (h : Inc x n) (d : Diverge x n r s)
    (base : Same x i r n) (start : Same x (i+k) j n) (pos : 0 < k)
    (le : k ≤ a) : Same x (i+k) j (a-k+n) := by
  suffices ∀ t, t+k ≤ a → Same x (i+k) j (t+n) by exact this _ (by omega)
  intro t ht
  induction t with
  | zero => simpa using start
  | succ t ih =>
    have old := ih (by omega)
    have late : Same x (i+k+t) (j+t) n := old.skip t (by omega)
    have eq : x (i+k+t+n)=x (j+t+n) := by
      apply Classical.byContradiction
      intro e
      have f := base.trans (block_eq.mp (h.common ⟨late,e⟩ d))
      rw [Nat.add_assoc] at f
      exact g.gap (k+t) (by omega) (by omega) f
    rw [Nat.add_assoc (i+k), Nat.add_assoc j] at eq
    rw [show t.succ+n=t+n+1 by omega]
    exact addSame old eq

theorem Loop.copy (g : Loop x n i a) (h : Inc x n) (d : Diverge x n i s)
    (eq : Same x i j (n+1)) : Same x i j (a+n) := by
  have := g.pos
  have t := g.walk h d (Same.refl _ _ _) (eq.skip 1 (by omega)) (by omega) (by omega)
  rw [show a+n=a-1+n+1 by omega]
  exact extendSame t (eq 0 (by omega))

theorem Loop.transfer (g : Loop x n i a) (e : Same x i j (a+n)) : Loop x n j a := by
  refine ⟨g.pos,(e.take (by omega)).symm.trans (g.close.trans (e.skip a (by omega))),?_⟩
  intro k hk ka f
  exact g.gap k hk ka ((e.take (by omega)).trans (f.trans (e.skip k (by omega)).symm))

theorem Loop.unique (f : Loop x n i a) (g : Loop x n i b) : a = b := by
  rcases Nat.lt_trichotomy a b with u|u|u
  · exact (g.gap a f.pos u f.close).elim
  · exact u
  exact (f.gap b g.pos u g.close).elim

theorem collideInterior (h : Inc x n) (d : Diverge x n r s)
    (g : Loop x n i a) (l' : Loop x n j b) (u : Same x i r n) (v : Same x j r n)
    (ki : 0 < k) (ka : k ≤ a) (lj : 0 < l) (lb : l ≤ b)
    (e : Same x (i+k) (j+l) n) : a-k=b-l := by
  have f (i j a b k l : Nat) (g : Loop x n i a) (l' : Loop x n j b)
      (u : Same x i r n) (v : Same x j r n)
      (ki : 0 < k) (ka : k ≤ a) (lj : 0 < l) (lb : l ≤ b)
      (e : Same x (i+k) (j+l) n) : b-l ≤ a-k := by
    by_contra bad
    have t := (g.walk h d u e ki ka).skip (a-k) (m:=n) (by omega)
    rw [show i+k+(a-k)=i+a by omega,Nat.add_assoc j] at t
    exact l'.gap (l+(a-k)) (by omega) (by omega) ((v.trans u.symm).trans (g.close.trans t))
  exact Nat.le_antisymm (f j i b a l k l' g v u lj lb ki ka e.symm) (f i j a b k l g l' u v ki ka lj lb e)
end Five
end
end

/-! ## Start -/

section
noncomputable section
open Finset
open scoped Classical
namespace Five
set_option maxHeartbeats 1600000
set_option linter.unusedSectionVars false
variable {α : Type} [Fintype α] {x : Nat → α} {i j n m a b k l r s : Nat}

theorem Inc.loopType (h : Inc x n) (d : Diverge x n i j)
    (gi : Loop x n i a) (gj : Loop x n j b) (e : Same x i k n) :
    Same x i k (a+n) ∨ Same x j k (b+n) := by
  by_cases w : x (i+n)=x (k+n)
  · exact .inl (gi.copy h d (addSame e w))
  have f := h.both d (show Diverge x n k i from ⟨e.symm,Ne.symm w⟩)
  rcases f with t | t
  · exact (w (block_eq.mp t.symm n (by omega))).elim
  exact .inr (gj.copy h d.symm (block_eq.mp t.symm))

theorem Inc.incoming (h : Inc x n) (d : Diverge x n i j)
    (gi : Loop x n i a) (gj : Loop x n j b)
    (c : Alive x (n+1) (block x (n+1) k)) (e : Same x i (k+1) n) :
    x k = x (i+(a-1)) ∨ x k = x (j+(b-1)) := by
  obtain ⟨u,hu,eq⟩ := c (i+1)
  have a0 : x u = x k := block_eq.mp eq 0 (by omega)
  have a1 := e.trans ((block_eq.mp eq.symm).skip 1 (m:=n) (by omega))
  let f := fun v => Same x i v n
  have aux (w : Nat) (hw : w ≤ u) (z : f w) :
      ∃ v, v ≤ u ∧ f v ∧ ∀ y, v<y → y ≤ u → ¬ f y := by
    have ex : ∃ m, f (u-m) := ⟨u-w,by rwa [show u-(u-w)=w by omega]⟩
    refine ⟨u-Nat.find ex,by omega,Nat.find_spec ex,?_⟩
    intro y hy uy fy
    exact Nat.find_min ex (m:=u-y) (by omega) (by rwa [show u-(u-y)=y by omega])
  obtain ⟨v,hv,hit,last⟩ := aux i (by omega) (Same.refl _ _ _)
  have endAt (z l : Nat) (g : Loop x n z l) (t : Same x z v (l+n)) :
      x k = x (z+(l-1)) := by
    have p := g.pos
    have q := g.transfer t
    have ve : v+l=u+1 := by
      rcases Nat.lt_trichotomy (v+l) (u+1) with w|w|w
      · exact (last (v+l) (by omega) (by omega) (Same.trans hit q.close)).elim
      · exact w
      have hh := q.gap (u+1-v) (by omega) (by omega)
      rw [show v+(u+1-v)=u+1 by omega] at hh
      exact (hh (Same.trans (Same.symm hit) a1)).elim
    have ht := t (l-1) (by omega)
    rw [show v+(l-1)=u by omega,a0] at ht
    exact ht.symm
  exact (h.loopType d gi gj hit).imp (endAt _ _ gi) (endAt _ _ gj)

theorem Inc.separate (h : Inc x n) (d : Diverge x n i j)
    (bi : Bi x n) (gi : Loop x n i a) (gj : Loop x n j b) :
    x (i+(a-1)) ≠ x (j+(b-1)) := by
  obtain ⟨u,v,r,s,q,f,e⟩ := bi
  have m := block_eq.mp ((h.common f d).trans e.symm)
  have p := h.incoming d gi gj q.first m
  have t := h.incoming d gi gj q.last (m.trans q.eq)
  intro g
  apply q.ne
  grind

theorem loopLower (h : Inc x n) (del : Delayed x) (d : Diverge x n i j)
    (bi : Bi x n) (gi : Loop x n i a) (gj : Loop x n j b) :
    a+b ≤ pR x n+1 := by
  have hi : Alive x n (block x n i) := trim (h.alive del d) 0 (by omega)
  have hj : Alive x n (block x n j) := trim (h.alive del d.symm) 0 (by omega)
  have inj (u l : Nat) (g : Loop x n u l) (e : Same x u i n) (k m : Nat)
      (hk : k<l) (hm : m<l) (eq : Same x (u+k) (u+m) n) : k=m := by
    by_cases z : k=0
    · subst k
      by_contra ne
      exact g.gap m (by omega) hm eq
    by_cases z' : m=0
    · subst m
      exact (g.gap k (by omega) hk eq.symm).elim
    have := collideInterior h d g g e e (by omega) (by omega) (by omega) (by omega) eq
    omega
  have cross (k l : Nat) (hk : k<a) (hl : l<b) (lp : 0<l)
      (eq : Same x (i+k) (j+l) n) : False := by
    by_cases z : k=0
    · subst k
      exact gj.gap l lp hl (d.1.symm.trans eq)
    have u := collideInterior h d gi gj (Same.refl _ _ _) d.1.symm (by omega)
      (by omega) lp (by omega) eq
    have m := gi.walk h d (Same.refl _ _ _) eq (by omega) (by omega)
    have e := m (a-k-1) (by omega)
    rw [show i+k+(a-k-1)=i+(a-1) by omega,show j+l+(a-k-1)=j+(b-1) by omega] at e
    exact h.separate d bi gi gj e
  let F := fun k => if k<a then block x n (i+k) else block x n (j+(k+1-a))
  have sub : Set.MapsTo F (↑(range (a+b-1)) : Set Nat) (↑(recurring x n)) := by
    intro k _
    simp only [F,mem_coe,recurs]
    split
    · exact h.persist del hi (by omega)
    exact h.persist del hj (by omega)
  have one : Set.InjOn F (↑(range (a+b-1)) : Set Nat) := by
    intro k hk l hl eq
    simp only [mem_coe,mem_range] at hk hl
    unfold F at eq
    split at eq <;> split at eq
    · exact inj _ _ gi (Same.refl _ _ _) k l (by omega) (by omega) (block_eq.mp eq)
    · exact (cross k (l+1-a) (by omega) (by omega) (by omega) (block_eq.mp eq)).elim
    · exact (cross l (k+1-a) (by omega) (by omega) (by omega) (block_eq.mp eq.symm)).elim
    · have := inj _ _ gj d.1.symm (k+1-a) (l+1-a) (by omega) (by omega) (block_eq.mp eq)
      omega
  have t := card_le_card_of_injOn F sub one
  rw [card_range] at t
  unfold pR
  omega
end Five
end
end

/-! ## Layout -/

section
noncomputable section
open Finset
open scoped Classical
namespace Five
set_option maxHeartbeats 1200000
set_option linter.unusedSectionVars false
variable {α : Type} [Fintype α] {x : Nat → α} {n i j m a b k l g S : Nat}

theorem spend
    (paid : ∀ i, i<S → ¬ Alive x n (block x n i))
    (inj : ∀ i j, i<j → j<S → ¬ Same x i j n) :
    S + pR x n ≤ p x n := by
  let C := (range S).image (block x n)
  have unique : Set.InjOn (block x n) (↑(range S) : Set Nat) := by
    intro i hi j hj e
    simp only [mem_coe,mem_range] at hi hj
    rcases Nat.lt_trichotomy i j with r|r|r
    · exact (inj i j r hj (block_eq.mp e)).elim
    · exact r
    exact (inj j i r hi (block_eq.mp e.symm)).elim
  have dis : Disjoint C (recurring x n) := by
    apply Finset.disjoint_left.mpr
    intro t ht h
    obtain ⟨i,hi,rfl⟩ := mem_image.mp ht
    exact paid i (mem_range.mp hi) ((recurs _).mp h)
  have sub : C ∪ recurring x n ⊆ factors x n := by
    intro t ht
    rcases mem_union.mp ht with e|e
    · obtain ⟨i,_,rfl⟩ := mem_image.mp e
      exact found _ _ _
    exact aliveOccurs ((recurs _).mp e)
  have r := card_le_card sub
  rw [card_union_of_disjoint dis,card_image_of_injOn unique,card_range] at r
  exact r

/-- Return lengths, chosen physical copies, the visible tail cutoff S,
and the remaining length g in the first (possibly partial) return. -/
structure Data where
  H : Nat
  a : Nat
  b : Nat
  c : Nat → Nat
  S : Nat
  l : Nat
  g : Nat

namespace Data
def ok (u : Data) (r : Nat) := r=u.a ∨ r=u.b
def Mark (u : Data) (x : Nat → α) (z : Nat) := Same x (u.c u.a) z u.H
def Gap (u : Data) (x : Nat → α) (z r : Nat) := Same x (u.c r) z (r+u.H)
def last (u : Data) (x : Nat → α) (r : Nat) := x (u.c r+(r-1))
def after (u : Data) (x : Nat → α) (r : Nat) := x (u.c r+u.H)
def D (u : Data) := u.a+u.b-u.H
/-- Reserve k units of the delay for the counting estimates.
At every level of the construction k ≤ S+D. -/
def W (u : Data) (k : Nat) := u.S+u.D-k
def first (u : Data) := u.S+u.g
end Data

structure Layout (x : Nat → α) (u : Data) : Prop where
  pos : 0 < u.a
  ord : u.a < u.b
  small : u.a ≤ u.H
  incoming : u.last x u.a ≠ u.last x u.b
  outgoing : u.after x u.a ≠ u.after x u.b
  head : ∀ r, u.ok r → u.Mark x (u.c r)
  loop : ∀ r, u.ok r → Loop x u.H (u.c r) r
  live : ∀ r, u.ok r → Alive x (r+u.H) (block x (r+u.H) (u.c r))
  init : u.ok u.l
  rest : 0 < u.g ∧ u.g ≤ u.l
  start : Same x (u.c u.l+(u.l-u.g)) u.S (u.g+u.H)
  cover : ∀ z, u.first ≤ z → u.Mark x z → ∃ r, u.ok r ∧ u.Gap x z r

namespace Layout
variable {u : Data}
theorem total (h : Layout x u) : u.H+u.D=u.a+u.b := by
  have ha := h.pos
  have hb := h.ord
  have m : Same x (u.c u.a) (u.c u.b) u.H := h.head _ (.inr rfl)
  have p := (h.loop _ (.inl rfl)).close
  have q := (h.loop _ (.inr rfl)).close
  unfold Data.D
  by_contra l
  apply h.outgoing
  unfold Data.after
  have i := p (u.H-u.a) (by omega)
  have j := q (u.H-u.b) (by omega)
  have r := p (u.H-u.a-u.b) (by omega)
  have s := q (u.H-u.a-u.b) (by omega)
  have t := m (u.H-u.a-u.b) (by omega)
  have v := m (u.H-u.a) (by omega)
  have w := m (u.H-u.b) (by omega)
  rw [show u.c u.a+u.a+(u.H-u.a)=u.c u.a+u.H by omega] at i
  rw [show u.c u.b+u.b+(u.H-u.b)=u.c u.b+u.H by omega] at j
  rw [show u.c u.a+u.a+(u.H-u.a-u.b)=u.c u.a+(u.H-u.b) by omega] at r
  rw [show u.c u.b+u.b+(u.H-u.a-u.b)=u.c u.b+(u.H-u.a) by omega] at s
  exact i.symm.trans (v.trans (s.symm.trans (t.symm.trans (r.trans (w.trans j)))))

theorem mark (h : Layout x u) (r : u.ok a) (e : u.Gap x i a) : u.Mark x i :=
  (h.head a r).trans (Same.take e (by omega))
theorem finish (h : Layout x u) (r : u.ok a) (e : u.Gap x i a) : u.Mark x (i+a) :=
  (h.head a r).trans (((h.loop a r).close).trans (Same.skip e a (by omega)))
theorem beginMark (h : Layout x u) : u.Mark x u.first := by
  have t := h.start.skip u.g (m:=u.H) (by omega)
  have r := h.rest
  rw [show u.c u.l+(u.l-u.g)+u.g=u.c u.l+u.l by omega] at t
  exact (h.head _ h.init).trans ((h.loop _ h.init).close.trans t)
theorem positive (h : Layout x u) (s : u.ok a) : 0<a := (h.loop _ s).pos
theorem gapType (h : Layout x u) (r : u.ok a) (s : u.ok b)
    (e : u.after x a = u.after x b) : a=b := by
  have t := h.outgoing
  rcases r with r|r <;> rcases s with s|s <;> grind
theorem prevType (h : Layout x u) (r : u.ok a) (s : u.ok b)
    (e : u.last x a = u.last x b) : a=b := by
  have t := h.incoming
  rcases r with r|r <;> rcases s with s|s <;> grind
theorem read (h : Layout x u) (r : u.ok a) (e : u.Gap x i a) :
    u.after x a = x (i+u.H) := e u.H (by have := h.positive r; omega)
theorem before (h : Layout x u) (r : u.ok a) (e : u.Gap x i a) :
    u.last x a = x (i+a-1) := by
  have := h.positive r
  rw [show i+a-1=i+(a-1) by omega]
  exact e _ (by omega)
theorem prev (h : Layout x u) (hi : u.first < i) (e : u.Mark x i) :
    ∃ r, u.ok r ∧ u.first+r ≤ i ∧ u.Gap x (i-r) r := by
  have ex : ∃ m, 0<m ∧ u.first+m ≤ i ∧ u.Mark x (i-m) :=
    ⟨i-u.first, by omega, by omega, by rw [show i-(i-u.first)=u.first by omega]; exact h.beginMark⟩
  let t := Nat.find ex
  obtain ⟨p,l,m⟩ := (Nat.find_spec ex : 0<t ∧ u.first+t ≤ i ∧ u.Mark x (i-t))
  obtain ⟨r,v,f⟩ := h.cover (i-t) (by omega) m
  have pr := h.positive v
  have eq : r=t := by
    rcases Nat.lt_trichotomy r t with k|k|k
    · have z := h.finish v f
      rw [show i-t+r=i-(t-r) by omega] at z
      exact (Nat.find_min ex (m:=t-r) (by change t-r<t;omega) ⟨by omega,by omega,z⟩).elim
    · exact k
    have g := (h.loop _ v).transfer f
    apply False.elim
    apply g.gap t p k
    rw [show i-t+t=i by omega]
    exact (Same.symm m).trans e
  subst r
  exact ⟨t,v,l,f⟩
end Layout
end Five
end
end

/-! ## Initial -/

section
noncomputable section
open Finset
open scoped Classical
namespace Five
set_option maxHeartbeats 1800000
set_option linter.unusedSectionVars false
variable {α : Type} [Fintype α] {x : Nat → α} {i j n m a b k l r s : Nat}

theorem Inc.recurrentCopy (h : Inc x n) (del : Delayed x)
    (d : Diverge x n i j) (g : Loop x n i a) :
    Alive x (a+n) (block x (a+n) i) := by
  intro N
  obtain ⟨u,hu,e⟩ := h.alive del d N
  exact ⟨u,hu,block_eq.mpr (g.copy h d (block_eq.mp e.symm)).symm⟩

theorem Inc.lead (h : Inc x n)
    (d : Diverge x n i j) (g : Loop x n i a) (q : Loop x n j b)
    (hs : Alive x n (block x n s)) :
    (∃ l, 0<l ∧ l ≤ a ∧ Same x (i+(a-l)) s (l+n)) ∨
    (∃ l, 0<l ∧ l ≤ b ∧ Same x (j+(b-l)) s (l+n)) := by
  obtain ⟨v,hv,ev⟩ := hs (i+1)
  have e : ∃ t, Same x i (v-t) n :=
    ⟨v-i,by rw [show v-(v-i)=i by omega]; exact Same.refl _ _ _⟩
  let t := Nat.find e
  have ht : t ≤ v-i := Nat.find_min' e (m:=v-i) (by rw [show v-(v-i)=i by omega]; exact Same.refl _ _ _)
  by_cases zero : t = 0
  · have st : Same x i (v-t) n := Nat.find_spec e
    rw [zero, Nat.sub_zero] at st
    rcases h.loopType d g q (st.trans (block_eq.mp ev)) with y|y
    · exact .inl ⟨a,g.pos,by omega,by simpa using y⟩
    · exact .inr ⟨b,q.pos,by omega,by simpa using y⟩
  have aux (u r z : Nat) (f : Loop x n u r) (dn : Diverge x n u z)
      (base : Same x u i n) (copy : Same x u (v-t) (r+n)) :
      ∃ l, 0<l ∧ l ≤ r ∧ Same x (u+(r-l)) s (l+n) := by
    have pa := f.pos
    have small : t < r := by
      by_contra bad
      have a := copy.skip r (m:=n) (by omega)
      rw [show v-t+r=v-(t-r) by omega] at a
      exact Nat.find_min e (m:=t-r) (show t-r<t by omega) (base.symm.trans (f.close.trans a))
    have eq := copy.skip t (m:=n) (by omega)
    rw [show v-t+t=v by omega] at eq
    have start := eq.trans (block_eq.mp ev)
    refine ⟨r-t,by omega,by omega,?_⟩
    rw [show r-(r-t)=t by omega]
    exact f.walk h dn (Same.refl _ _ _) start (by omega) (by omega)
  exact (h.loopType d g q (Nat.find_spec e)).imp
    (aux i a j g d (Same.refl _ _ _)) (aux j b i q d.symm d.1.symm)

theorem seedLayout (h : Inc x n) (del : Delayed x) (bi : Bi x n)
    (d : Diverge x n i j) (g : Loop x n i a) (q : Loop x n j b)
    (small : a≤n) (ord : a<b) (s : Nat) (hs : Alive x n (block x n s)) :
    ∃ u : Data, Layout x u ∧ u.H=n ∧ u.a=a ∧ u.b=b ∧ u.S=s := by
  let c := fun r : Nat => if r=a then i else j
  have ca : c a=i := by simp [c]
  have cb : c b=j := by simp [c,Nat.ne_of_gt ord]
  have lead : ∃ l t, (l=a ∨ l=b) ∧ (0<t ∧ t≤l) ∧ Same x (c l+(l-t)) s (t+n) := by
    rcases h.lead d g q hs with ⟨t,p,v,e⟩|⟨t,p,v,e⟩
    · exact ⟨a,t,.inl rfl,⟨p,v⟩,by rwa [ca]⟩
    · exact ⟨b,t,.inr rfl,⟨p,v⟩,by rwa [cb]⟩
  obtain ⟨l,t,ls,pt,st⟩ := lead
  refine ⟨⟨n,a,b,c,s,l,t⟩,?_,rfl,rfl,rfl,rfl⟩
  refine ⟨g.pos,ord,small,?_,?_,?_,?_,?_,ls,pt,st,?_⟩
  · simpa only [Data.last,ca,cb] using (show x (i+(a-1)) ≠ x (j+(b-1)) from h.separate d bi g q)
  · simpa only [Data.after,ca,cb] using d.2
  · intro r hr
    change r=a ∨ r=b at hr
    change Same x (c a) (c r) n
    rcases hr with rfl|rfl
    · exact Same.refl _ _ _
    · rw [ca,cb]; exact d.1
  · intro r hr
    change r=a ∨ r=b at hr
    change Loop x n (c r) r
    rcases hr with hr|hr
    · rwa [hr,ca]
    · rwa [hr,cb]
  · intro r hr
    change r=a ∨ r=b at hr
    change Alive x (r+n) (block x (r+n) (c r))
    rcases hr with hr|hr
    · rw [hr,ca]; exact h.recurrentCopy del d g
    · rw [hr,cb]; exact h.recurrentCopy del d.symm q
  · intro z _ ez
    change Same x (c a) z n at ez
    rw [ca] at ez
    change ∃ r, (r=a ∨ r=b) ∧ Same x (c r) z (r+n)
    rcases h.loopType d g q ez with e|e
    · exact ⟨a,.inl rfl,by rwa [ca]⟩
    · exact ⟨b,.inr rfl,by rwa [cb]⟩

theorem init (del : Delayed x) (low : Ceiling x) (e N : Nat)
    (rate : ∀ n, N ≤ n → 3*p x n+16 < 5*n+3*e) :
    ∃ u : Data, Layout x u ∧ N ≤ u.H ∧
      (∀ i, i < u.S → ¬ Alive x u.H (block x u.H i)) ∧
      u.a+u.b ≤ pR x u.H+1 ∧ 3*u.W e < 2*u.H := by
  obtain ⟨n,hn,h,bi⟩ := bispecial low del (N+3*e+2)
  have bound := rate n (by omega)

  have ex : ∃ i, Alive x n (block x n i) := by
    obtain ⟨v,hv⟩ := late x n
    exact ⟨v,hv v (by omega)⟩
  let S := Nat.find ex
  have paid (i : Nat) (hi : i<S) := Nat.find_min ex hi
  have cost : S+pR x n ≤ p x n := spend paid
    (fun i j ij hjs t => paid i (by omega) (h.repeatAlive del ij t))
  obtain ⟨_,_,i,j,_,d,_⟩ := show Bi x n from bi
  obtain ⟨a,g⟩ := loopAt (trim (h.alive del d) 0 (m:=n) (by omega))
  obtain ⟨b,q⟩ := loopAt (trim (h.alive del d.symm) 0 (m:=n) (by omega))
  simp only [Nat.add_zero] at g q
  have r := loopLower h del d bi g q
  have ne : a≠b := by
    intro eq
    subst b
    have p := g.pos
    have t := g.close (n-a) (by omega)
    have u := q.close (n-a) (by omega)
    rw [show i+a+(n-a)=i+n by omega] at t
    rw [show j+a+(n-a)=j+n by omega] at u
    exact d.2 (t.symm.trans ((d.1 (n-a) (by omega)).trans u))
  have start : ∃ u : Data, Layout x u ∧ u.H=n ∧ u.a+u.b=a+b ∧ u.S=S := by
    rcases Nat.lt_or_gt_of_ne ne with l|l
    · obtain ⟨u,z,c,m,f,y⟩ := seedLayout h del bi d g q (by omega) l S (Nat.find_spec ex)
      exact ⟨u,z,c,by omega,y⟩
    · obtain ⟨u,z,c,m,f,y⟩ := seedLayout h del bi d.symm q g (by omega) l S (Nat.find_spec ex)
      exact ⟨u,z,c,by omega,y⟩
  obtain ⟨u,z,c,m,y⟩ := start
  refine ⟨u,z,by omega,by rw [c,y]; exact paid,by rw [c]; omega,?_⟩
  have total := z.total
  unfold Data.W
  omega
end Five
end
end
