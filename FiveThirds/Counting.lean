module

public import FiveThirds.Returns

@[expose] public section

/-! ## Reserve -/

section
open Finset
open scoped Classical
noncomputable section
namespace Five
set_option maxHeartbeats 1800000
set_option linter.unusedSectionVars false
variable {α : Type} [Fintype α] {x : Nat → α} {u v : Data} {n m i j k l a b : Nat}

def Data.endsAt (u : Data) (x : Nat → α) (n : Nat) (w : Block α n) :=
  u.H < n ∧ ∀ t (h : t < u.H) (_ : u.H < n), w ⟨n-u.H+t,by omega⟩ = x (u.c u.a+t)

def forks (x : Nat → α) (u : Data) (n : Nat) :=
  (R x n).filter (u.endsAt x n)
def fee (x : Nat → α) (u : Data) (n : Nat) := (forks x u n).card - 1
def pile (x : Nat → α) (u : Data) : Nat → Nat
  | 0 => 0
  | n+1 => pile x u n + fee x u n

def Reserve (x : Nat → α) (u : Data) :=
  ∀ m, u.H < m → u.b < m → m + u.D + pile x u m ≤ pR x m + 1

theorem feeZero (x : Nat → α) (u : Data) (h : n ≤ u.H) : fee x u n = 0 := by
  have e : forks x u n = ∅ := by
    apply eq_empty_of_forall_notMem
    intro w hw
    have := (mem_filter.mp hw).2.1
    omega
  simp [fee,e]

theorem pileZero (x : Nat → α) (u : Data) (h : n ≤ u.H) : pile x u n = 0 := by
  induction n with
  | zero => rfl
  | succ n ih => rw [pile,ih (by omega), feeZero x u (by omega), Nat.add_zero]

theorem initialReserve (del : Delayed x) (f : Layout x u) (h : u.a+u.b ≤ pR x u.H+1) :
    Reserve x u := by
  intro m hm tmp
  clear tmp
  replace hm : u.H ≤ m := Nat.le_of_lt hm
  induction m,hm using Nat.le_induction with
  | base => rw [pileZero x u (by omega),Nat.add_zero,f.total]; exact h
  | succ m _ ih =>
    have sub : forks x u m ⊆ R x m := filter_subset _ _
    have := card_le_card sub
    have := hasBranch del m
    have := recCost x m
    rw [pile]
    unfold fee
    omega

/-- A right-special recurrent block of length H + k ending in the
marker, preceded immediately by the letter belonging to return r. -/
def Twig (x : Nat → α) (u : Data) (r k : Nat) :=
  ∃ w ∈ forks x u (u.H+k), ∀ e : k-1 < u.H+k, w ⟨k-1,e⟩ = u.last x r
def Direction (x : Nat → α) (u : Data) (r : Nat) :=
  ∀ k, 0<k → Twig x u r k

theorem tagTwig (e : i + n = j + u.H) (lt : i<j) (mark : u.Mark x j)
    (r : Nat) (pre : x (j-1) = u.last x r) (s : block x n i ∈ R x n) :
    Twig x u r (j-i) := by
  obtain rfl : n = u.H+(j-i) := by omega
  refine ⟨_,mem_filter.mpr ⟨s,by omega,?_⟩,?_⟩
  · intro t ht _
    unfold block
    dsimp only
    rw [show i+(u.H+(j-i)-u.H+t)=j+t by omega]
    exact (mark t ht).symm
  · intro h
    unfold block
    dsimp only
    rwa [show i+(j-i-1)=j-1 by omega]

theorem twigOfSplit (hi : Alive x (u.H+k+1) (block x (u.H+k+1) i))
    (hj : Alive x (u.H+k+1) (block x (u.H+k+1) j))
    (d : Diverge x (u.H+k) i j) (mark : u.Mark x (i+k))
    (pre : x (i+k-1) = u.last x a) (_p : 0<k) :
    ∀ l, 0<l → l≤k → Twig x u a l := by
  intro l hl le
  have t := rightSpecial (n:=u.H+l)
    (trim hi (k-l) (by omega)) (trim hj (k-l) (by omega))
    (d.1.skip _ (by omega)) (by
      rw [show i+(k-l)+(u.H+l)=i+(u.H+k) by omega,show j+(k-l)+(u.H+l)=j+(u.H+k) by omega]
      exact d.2)
  have w := tagTwig (i:=i+(k-l)) (j:=i+k) (by omega : i+(k-l)+(u.H+l)=i+k+u.H)
    (by omega) mark a pre t
  rwa [show i+k-(i+(k-l))=l by omega] at w

theorem addTwo (f : Layout x u) (ar : u.ok a) (br : u.ok b) (ab : a ≠ b)
    (l : Twig x u a k) (r : Twig x u b k) (p : 0<k) :
    1 ≤ fee x u (u.H+k) := by
  obtain ⟨w,hw,v⟩ := l
  obtain ⟨z,hz,t⟩ := r
  have ne : w ≠ z := by
    intro e
    subst z
    exact ab (f.prevType ar br ((v (by omega)).symm.trans (t (by omega))))
  have := Finset.one_lt_card.mpr ⟨w,hw,z,hz,ne⟩
  unfold fee
  omega

def Quiet (x : Nat → α) (u : Data) (a L : Nat) :=
  ∀ k, 0<k → k≤L → Twig x u a k

theorem paidExtra (f : Layout x u) (ar : u.ok a) (br : u.ok b) (ab : a ≠ b)
    (dir : Direction x u a) (extra : Quiet x u b k) (m : Nat) :
    min k (m-(u.H+1)) ≤ pile x u m := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [pile]
    by_cases h : u.H < m ∧ m ≤ u.H+k
    · have t := addTwo f ar br ab (dir (m-u.H) (by omega)) (extra _ (by omega) (by omega)) (by omega)
      rw [Nat.add_sub_cancel' (by omega)] at t
      omega
    omega

def SuffixStep (x : Nat → α) (u v : Data) (a : Nat) :=
  u.H < v.H ∧ u.Mark x (v.c v.a + (v.H-u.H)) ∧
  x (v.c v.a + (v.H-u.H-1)) = u.last x a

theorem reserveStep (f : Layout x u) (ar : u.ok a) (br : u.ok b) (ab : a ≠ b)
    (dir : Direction x u a) (extra : Quiet x u b k)
    (res : Reserve x u) (suf : SuffixStep x u v a)
    (d : v.D=u.D+k) (vb : u.b ≤ v.b) (large : u.H+k ≤ v.b ∨ u.H+k ≤ v.H) :
    Reserve x v := by
  obtain ⟨vh,mm,prev⟩ := suf
  have rel (m : Nat) : pile x v m + min k (m-(u.H+1)) ≤ pile x u m := by
    induction m with
    | zero => simp [pile]
    | succ m ih =>
      have sub : forks x v m ⊆ forks x u m := by
        intro w hw
        obtain ⟨r,l,e⟩ := mem_filter.mp hw
        refine mem_filter.mpr ⟨r,by omega,?_⟩
        intro t ht _
        have c := e (v.H-u.H+t) (by omega) l
        rw [mm t ht,Nat.add_assoc,← c]
        apply congrArg w
        apply Fin.ext
        dsimp; omega
      have lo := card_le_card sub
      rw [pile,pile]
      by_cases h : u.H < m ∧ m ≤ u.H+k
      · have t := addTwo f ar br ab (dir (m-u.H) (by omega)) (extra _ (by omega) (by omega)) (by omega)
        rw [Nat.add_sub_cancel' (by omega)] at t
        by_cases sm : (forks x v m).card = 0
        · unfold fee at *; omega
        obtain ⟨z,hz,tag⟩ := extra (m-u.H) (by omega) (by omega)
        obtain ⟨z,hz,tag⟩ : ∃ w ∈ forks x u m, ∀ e : m-u.H-1 < m, w ⟨m-u.H-1,e⟩ = u.last x b := by
          generalize he : m-u.H = l at *
          have hl : m=u.H+l := by omega
          subst m
          exact ⟨z,hz,tag⟩
        have ss : forks x v m ⊂ forks x u m := by
          refine ⟨sub,fun hh => ?_⟩
          obtain ⟨_,l,e⟩ := mem_filter.mp (hh hz)
          have c := e (v.H-u.H-1) (by omega) l
          have w : z ⟨m-u.H-1,by omega⟩ = u.last x a := by
            rw [← prev,← c]
            apply congrArg z
            apply Fin.ext
            dsimp; omega
          exact ab (f.prevType ar br (w.symm.trans (tag (by omega))))
        have := card_lt_card ss
        unfold fee at *
        omega
      unfold fee
      omega
  intro m a1 a2
  have := res m (by omega) (by omega)
  have := rel m
  omega
end Five
end
end

/-! ## Charge -/

section
open Finset
open scoped Classical
noncomputable section
namespace Five
set_option maxHeartbeats 1000000
set_option linter.unusedSectionVars false
variable {α : Type} [Fintype α] {x : Nat → α} {u v : Data} {e n m i j k l a b : Nat}

def Paid (x : Nat → α) (S n : Nat) := ∀ i, i<S → ¬ Alive x n (block x n i)
theorem Paid.mono (h : Paid x i n) (l : n ≤ m) : Paid x i m :=
  fun j hj t => h j hj (trim t 0 (by omega))

structure Level (x : Nat → α) (e : Nat) (u : Data) : Prop extends Layout x u where
  bound : ∀ n, u.H ≤ n → 3*p x n + 16 < 5*n + 3*e
  reserve : Reserve x u
  past : Paid x u.S (u.H+u.g+2)
  safe : ∀ i j n, i < j → Same x i j n → (u.S+u.a ≤ j ∨ u.H ≤ n) → n+e < j
  enough : e ≤ u.S+u.D
  room : u.W e < u.a+u.b
  slack : u.W e < u.b ∨ 3*u.W e < 2*u.H

theorem Level.charge (w : Level x e u) (bnd : u.H ≤ m) (bnd' : u.b ≤ m)
    (before : Paid x (u.S+i) (m+2)) (sm : u.S+i ≤ m+2+e)
    (rate : k ≤ pile x u (m+2)) : 3*(u.W e+i+k) < 2*m := by
  have t := w.reserve (m+2) (by omega) (by omega)
  have co := w.bound (m+2) (by omega)
  have inj (r s : Nat) (l : r<s) (v : s < u.S+i) (q : Same x r s (m+2)) : False := by
    have a := w.safe r s (m+2) l q (.inr (by omega))
    omega
  have := spend before inj
  have := w.enough
  unfold Data.W
  omega

theorem Level.basic (w : Level x e u) (h : u.H+u.g ≤ m) (v : u.b ≤ m)
    (r : k ≤ pile x u (m+2)) : 3*(u.W e+k)<2*m := by
  have a := w.total
  have b := w.room
  unfold Data.W at b
  exact w.charge (i:=0) (by omega) v (w.past.mono (by omega)) (by omega) r

theorem Level.normal (w : Level x e u) (ar : u.ok a) (br : u.ok b) (ab : a≠b)
    (dir : Direction x u a) (extra : Quiet x u b k) :
    3*(u.W e+k) < 2*max u.b (u.H+max u.g k) := by
  apply w.basic (by omega) (by omega)
  have t := paidExtra w.toLayout ar br ab dir extra (max u.b (u.H+max u.g k)+2)
  omega

/-- A forbidden test has a left endpoint one letter before the mark. -/
def Failed (x : Nat → α) (u : Data) (i k : Nat) :=
  u.g ≤ i ∧ ¬Alive x (u.H+k+2) (block x (u.H+k+2) (u.S+i-1))

theorem Level.discard (w : Level x e u) (f : Failed x u i k) :
    Paid x (u.S+i) (u.H+k+i+2) := by
  intro j hj live
  obtain ⟨l,h⟩ := f
  by_cases q : j<u.S
  · exact w.past j q (trim live 0 (by omega))
  apply h
  have t := trim live (u.S+i-1-j) (m:=u.H+k+2) (by omega)
  rwa [show j+(u.S+i-1-j)=u.S+i-1 by omega] at t

theorem Level.failedCost (w : Level x e u)
    (f : Failed x u i l) (le : l ≤ k)
    (r : k ≤ pile x u (max u.b (u.H+k)+i+2)) :
    3*(u.W e+k)+i < 2*max u.b (u.H+k) := by
  have a := w.total
  have b := w.room
  unfold Data.W at b
  have t := w.charge (m:=max u.b (u.H+k)+i) (by omega) (by omega)
    ((w.discard f).mono (by omega)) (by omega) r
  omega
theorem Level.fail (w : Level x e u) (ar : u.ok a) (br : u.ok b) (ab : a≠b)
    (dir : Direction x u a) (extra : Quiet x u b k)
    (f : Failed x u i l) (le : l ≤ k) :
    3*(u.W e+k)+i < 2*max u.b (u.H+k) := by
  apply w.failedCost f le
  have := paidExtra w.toLayout ar br ab dir extra (max u.b (u.H+k)+i+2)
  omega
end Five
end
end

/-! ## Direction -/

section
open Finset
open scoped Classical
noncomputable section
namespace Five
set_option linter.unusedSectionVars false
set_option maxHeartbeats 2000000
variable {α : Type} [Fintype α] {x : Nat → α} {u : Data} {i j n a b m t k : Nat}

theorem Layout.through (f : Layout x u) (l : u.first ≤ i) :
    ∃ z r, u.first ≤ z ∧ z≤i ∧ i<z+r ∧ u.ok r ∧ u.Gap x z r := by
  have ex : ∃ m, u.first+m ≤ i ∧ u.Mark x (i-m) :=
    ⟨i-u.first, by omega, by rw [show i-(i-u.first)=u.first by omega]; exact f.beginMark⟩
  let t := Nat.find ex
  obtain ⟨p,h⟩ := (Nat.find_spec ex : u.first+t ≤ i ∧ u.Mark x (i-t))
  obtain ⟨r,hr,g⟩ := f.cover (i-t) (by omega) h
  refine ⟨i-t,r,by omega,by omega,?_,hr,g⟩
  by_contra w
  have m := f.finish hr g
  have := f.positive hr
  rw [show i-t+r=i-(t-r) by omega] at m
  exact Nat.find_min ex (m:=t-r) (show t-r<t by omega) ⟨by omega,m⟩

theorem Layout.readGap (f : Layout x u) (l : u.first ≤ j)
    (r : u.ok a) (g : u.Gap x i a) (e : Same x i j (u.H+1)) : u.Gap x j a := by
  obtain ⟨s,hs,z⟩ := f.cover j l ((f.mark r g).trans (e.take (by omega)))
  have t := f.gapType r hs ((f.read r g).trans ((e u.H (by omega)).trans (f.read hs z).symm))
  rwa [t]

theorem Layout.endBranch (f : Layout x u) (l : u.first ≤ i) (hi : i<j)
    (d : Diverge x (u.H+k) i j) (h : u.b ≤ k) : u.Mark x (i+k) := by
  obtain ⟨z,r,lo,le,lt,v,g⟩ := f.through (i:=i+k) (by omega)
  by_cases he : z=i+k
  · subst z; exact f.mark v g
  have hr : r≤u.b := by have := f.ord; rcases v with t|t <;> omega
  have e := d.1.skip (z-i) (m:=u.H+1) (by omega)
  rw [show i+(z-i)=z by omega] at e
  have q := f.readGap (by omega) v g e
  have w := (Same.symm g).trans q
  have e' := w (i+(u.H+k)-z) (by omega)
  rw [show z+(i+(u.H+k)-z)=i+(u.H+k) by omega,
    show j+(z-i)+(i+(u.H+k)-z)=j+(u.H+k) by omega] at e'
  exact (d.2 e').elim

theorem Layout.arbitrary (f : Layout x u) (del : Delayed x) (k : Nat) :
    ∃ a, u.ok a ∧ Quiet x u a k := by
  let l := u.b+k+1
  obtain ⟨N,hN⟩ := late x (u.H+l+1)
  obtain ⟨i,j,hi,ij,eq,ne⟩ := branchLate del (u.H+l) (N+u.first)
  have mark := f.endBranch (by omega) ij (show Diverge x (u.H+l) i j from ⟨eq,ne⟩)
    (by unfold l; omega)
  obtain ⟨r,hr,le,g⟩ := f.prev (by unfold l; omega) mark
  have p := f.before hr g
  rw [show i+l-r+r=i+l by omega] at p
  refine ⟨r,hr,fun t ht tk => ?_⟩
  exact twigOfSplit (hN i (by omega)) (hN j (by omega)) ⟨eq,ne⟩ mark p.symm
    (by unfold l; omega) t ht (by unfold l; omega)

structure Oriented (x : Nat → α) (u : Data) (a b : Nat) : Prop where
  p : u.ok a
  q : u.ok b
  ne : a ≠ b
  dir : Direction x u a

theorem orient (f : Layout x u) (del : Delayed x) : ∃ a b, Oriented x u a b := by
  have ord := f.ord
  by_cases d : Direction x u u.a
  · exact ⟨u.a,u.b,.inl rfl,.inr rfl,by omega,d⟩
  unfold Direction at d
  simp only [not_forall] at d
  obtain ⟨l,hl,no⟩ := d
  refine ⟨u.b,u.a,.inr rfl,.inl rfl,by omega,?_⟩
  intro k hk
  obtain ⟨r,h,w⟩ := f.arbitrary del (l+k)
  rcases h with rfl|rfl
  · exact (no (w l hl (by omega))).elim
  exact w k hk (by omega)

/-- Lift a recurrent split back to two arbitrarily late occurrences. -/
theorem witnesses (w : Block α n) (h : w ∈ R x n) (N : Nat) :
    ∃ i j, N ≤ i ∧ N ≤ j ∧ block x n i = w ∧ Diverge x n i j := by
  obtain ⟨_,a,ha,b,hb,r,s,ne⟩ := mem_filter.mp h
  obtain ⟨i,hi,rfl⟩ := (recurs _).mp ha N
  obtain ⟨j,hj,rfl⟩ := (recurs _).mp hb N
  have e : Same x i j n := block_eq.mp (r.trans s.symm)
  exact ⟨i,j,hi,hj,r,e,fun eq => ne (block_eq.mpr (addSame e eq))⟩

theorem Twig.late (t : Twig x u a k) (p : 0<k) (N : Nat) :
    ∃ i j, N ≤ i ∧ N ≤ j ∧ Diverge x (u.H+k) i j ∧ u.Mark x (i+k) ∧
      x (i+k-1)=u.last x a := by
  obtain ⟨w,hw,h⟩ := t
  obtain ⟨r,b,d⟩ := mem_filter.mp hw
  obtain ⟨i,j,hi,hj,rfl,e⟩ := witnesses w r N
  refine ⟨i,j,hi,hj,e,?_,?_⟩
  · intro l hl
    have := d l hl b
    simp only [block] at this
    rw [show i+(u.H+k-u.H+l)=i+k+l by omega] at this
    exact this.symm
  · have := h (by omega)
    simp only [block] at this
    rwa [show i+(k-1)=i+k-1 by omega] at this
end Five
end
end

/-! ## Trains -/

section
open Finset
open scoped Classical
noncomputable section
namespace Five
set_option maxHeartbeats 1800000
set_option linter.unusedSectionVars false
variable {α : Type} [Fintype α] {x : Nat → α} {u : Data} {i j n a b m t k l r s : Nat}

theorem Oriented.either (o : Oriented x u a b) (h : u.ok r) : r=a ∨ r=b := by
  have := o.ne
  have := o.p
  have := o.q
  unfold Data.ok at *
  omega
theorem Oriented.sum (o : Oriented x u a b) : a+b=u.a+u.b := by
  have := o.ne
  have := o.p
  have := o.q
  unfold Data.ok at *
  omega

/-- At least n consecutive returns of the indicated type. -/
def Train (x : Nat → α) (u : Data) (z b n : Nat) :=
  u.Mark x z ∧ ∀ i, i<n → u.Gap x (z+i*b) b

theorem Train.begin (h : Train x u i b (n+1)) : u.Gap x i b := by simpa using h.2 0 (by omega)
theorem Train.done (f : Layout x u) (hb : u.ok b) (h : Train x u i b n) :
    u.Mark x (i+n*b) := by
  cases n with
  | zero => simpa using h.1
  | succ n => rw [Nat.succ_mul,← Nat.add_assoc]; exact f.finish hb (h.2 n (by omega))

theorem Train.cons (f : Layout x u) (hb : u.ok b) (g : u.Gap x i b)
    (h : Train x u (i+b) b n) : Train x u i b (n+1) := by
  refine ⟨f.mark hb g,?_⟩
  rintro (_|r) hr
  · simpa using g
  rw [Nat.succ_mul,Nat.add_comm (r*b) b,← Nat.add_assoc]
  exact h.2 _ (by omega)

theorem Train.rest (f : Layout x u) (hb : u.ok b)
    (h : Train x u i b (n+1)) : Train x u (i+b) b n := by
  refine ⟨f.finish hb h.begin,?_⟩
  intro r hr
  have e := h.2 (r+1) (by omega)
  rwa [Nat.succ_mul,Nat.add_comm (r*b) b,← Nat.add_assoc] at e

theorem Train.take (h : Train x u i b n) (le : m≤n) : Train x u i b m :=
  ⟨h.1,fun r hr => h.2 r (by omega)⟩

theorem Train.lastGap (h : Train x u i b (n+1)) :
    u.Gap x (i+n*b) b := h.2 n (by omega)

theorem Train.same (f : Layout x u) (hb : u.ok b)
    (h : Train x u i b n) (g : Train x u j b n) :
    Same x i j (n*b+u.H) := by
  induction n generalizing i j with
  | zero => simpa only [Nat.zero_mul,Nat.zero_add] using (Same.symm h.1).trans g.1
  | succ n ih =>
    have p := ih (h.rest f hb) (g.rest f hb)
    rw [Nat.succ_mul,Nat.add_comm (n*b) b,Nat.add_assoc]
    exact (Same.take ((Same.symm h.begin).trans g.begin) (m:=b) (by omega)).join p

theorem Train.transfer (_f : Layout x u) (_hb : u.ok b)
    (h : Train x u i b n) (e : Same x i j (n*b+u.H)) : Train x u j b n := by
  refine ⟨(Same.trans h.1 (e.take (by omega))),?_⟩
  intro k hk
  have p := Nat.mul_le_mul_right b hk
  rw [Nat.succ_mul] at p
  exact (Same.trans (h.2 k hk) (e.skip (k*b) (by omega)))

theorem gapNe (f : Layout x u) (o : Oriented x u a b)
    (s : u.Gap x i a) (t : u.Gap x j b) : x (i+u.H) ≠ x (j+u.H) :=
  fun e => o.ne (f.gapType o.p o.q ((f.read o.p s).trans (e.trans (f.read o.q t).symm)))

theorem trainSplit (f : Layout x u) (o : Oriented x u a b) (p : Train x u i b n)
    (q : Train x u j b n) (s : u.Gap x (i+n*b) a) (t : u.Gap x (j+n*b) b) :
    Diverge x (u.H+n*b) i j := by
  rw [Nat.add_comm u.H]
  refine ⟨Train.same f o.q p q,?_⟩
  rw [← Nat.add_assoc,← Nat.add_assoc]
  exact gapNe f o s t

theorem Layout.gapUnique (f : Layout x u) (r : u.ok a) (s : u.ok b)
    (p : u.Gap x i a) (q : u.Gap x i b) : a=b :=
  f.gapType r s ((f.read r p).trans (f.read s q).symm)

theorem Layout.seen (f : Layout x u) (v : u.ok a) (N : Nat) : ∃ j, N ≤ j ∧ u.Gap x j a := by
  obtain ⟨j,l,e⟩ := f.live a v N
  exact ⟨_,l,block_eq.mp e.symm⟩

theorem Layout.reaches (f : Layout x u) (o : Oriented x u a b)
    (p : u.first ≤ i) (m : u.Mark x i) :
    ∃ n, Train x u i b n ∧ u.Gap x (i+n*b) a := by
  obtain ⟨j,jh,g⟩ := f.seen o.p i
  have z : ∃ n, ¬ u.Gap x (i+n*b) b := by
    by_contra bad
    simp only [not_exists,not_not] at bad
    have bp := f.positive o.q
    let d := (j-i)/b
    have t : i+d*b ≤ j := by
      have := Nat.div_mul_le_self (j-i) b
      unfold d; omega
    have t' : j<i+d*b+b := by
      have h := Nat.mod_add_div (j-i) b
      rw [Nat.mul_comm] at h
      have := Nat.mod_lt (j-i) bp
      unfold d; omega
    by_cases e : i+d*b=j
    · have a := bad d
      rw [e] at a
      exact o.ne (f.gapUnique o.p o.q g a)
    have r := ((f.loop _ o.q).transfer (bad d)).gap (j-(i+d*b)) (by omega) (by omega)
    rw [show i+d*b+(j-(i+d*b))=j by omega] at r
    exact r ((Same.symm (f.mark o.q (bad d))).trans (f.mark o.p g))
  let n := Nat.find z
  have train : Train x u i b n := ⟨m,fun k hk => Classical.byContradiction (Nat.find_min z hk)⟩
  obtain ⟨r,hr,q⟩ := f.cover (i+n*b) (by omega) (train.done f o.q)
  rcases o.either hr with rfl|rfl
  · exact ⟨n,train,q⟩
  exact (Nat.find_spec z q).elim

def Frequent (x : Nat → α) (u : Data) (b n : Nat) :=
  Often (fun i => Train x u i b n)

theorem quietTrain (f : Layout x u) (o : Oriented x u a b) (freq : Frequent x u b (n+1)) :
    Quiet x u b (n*b) := by
  by_cases z : n=0
  · subst n; intro k p r; simp at r; omega
  have pos := Nat.mul_pos (show 0<n by omega) (f.positive o.q)
  obtain ⟨N,hN⟩ := late x (u.H+n*b+1)
  obtain ⟨i,l,w⟩ := freq (N+u.first)
  obtain ⟨d,t,y⟩ := f.reaches o (by omega : u.first ≤ i+(n+1)*b) (w.done f o.q)
  have both : Train x u i b (n+1+d) := by
    refine ⟨w.1,?_⟩
    intro k hk
    by_cases h : k<n+1
    · exact w.2 _ h
    have r := t.2 (k-(n+1)) (by omega)
    rw [Nat.add_assoc,← Nat.add_mul, Nat.add_sub_cancel' (by omega)] at r
    exact r
  let j := i+(d+1)*b
  have g : Train x u j b n := by
    have m := (both.take (show d+1≤n+1+d by omega)).done f o.q
    refine ⟨m,?_⟩
    intro k hk
    unfold j
    rw [Nat.add_assoc,← Nat.add_mul]
    exact both.2 _ (by omega)
  rw [Nat.add_assoc,← Nat.add_mul,show n+1+d=d+1+n by omega,Nat.add_mul,← Nat.add_assoc] at y
  have dv := trainSplit f o g (w.take (by omega)) y w.lastGap
  have pre : x (j+n*b-1) = u.last x b := by
    cases n with
    | zero => contradiction
    | succ n =>
      rw [Nat.succ_mul,← Nat.add_assoc]
      exact (f.before o.q g.lastGap).symm
  exact twigOfSplit (hN j (by unfold j; omega)) (hN i (by omega)) dv (g.done f o.q) pre pos
end Five
end
end

/-! ## Maximal -/

section
open Finset
open scoped Classical
noncomputable section
namespace Five
set_option linter.unusedSectionVars false
set_option maxHeartbeats 1800000
variable {α : Type} [Fintype α] {x : Nat → α} {u : Data} {i j n a b m t k l r s e : Nat}

def Stop (x : Nat → α) (u : Data) (a b z n : Nat) :=
  x (z-1)=u.last x a ∧ Train x u z b n ∧ u.Gap x (z+n*b) a

def Common (x : Nat → α) (u : Data) (a b n : Nat) :=
  Often (fun z => Stop x u a b z n)
structure Maximal (x : Nat → α) (u : Data) (a b n : Nat) : Prop extends Oriented x u a b where
  yes : Common x u a b (n+1)
  no : ¬Frequent x u b (n+2)
  quiet : Quiet x u b (n*b)

theorem Oriented.pp (o : Oriented x u a b) (f : Layout x u) :
    Common x u a b 0 := by
  intro N
  obtain ⟨i,j,hi,hj,d,m,p⟩ := (o.dir 1 (by omega)).late (by omega) (N+u.first)
  have q := d.1.skip 1 (m:=u.H) (by omega)
  have v := (Same.trans m q)
  obtain ⟨r,hr,gi⟩ := f.cover (i+1) (by omega) m
  obtain ⟨s,hs,gj⟩ := f.cover (j+1) (by omega) v
  have ne : r≠s := by
    intro w
    subst s
    have t := (f.read hr gi).symm.trans (f.read hr gj)
    rw [show i+1+u.H=i+(u.H+1) by omega,show j+1+u.H=j+(u.H+1) by omega] at t
    exact d.2 t
  rcases o.either hr with h|h
  · subst r
    exact ⟨i+1,by omega,p,⟨m,by simp⟩,by simpa using gi⟩
  have h' := (o.either hs).resolve_right (by omega)
  subst s
  have t := d.1 0 (by omega)
  simp at p t
  exact ⟨j+1,by omega,by simpa using t.symm.trans p,⟨v,by simp⟩,by simpa using gj⟩

theorem Layout.noLong (w : Level x e u) (o : Oriented x u a b) :
    ∃ n, ¬ Frequent x u b (n+1) := by
  let n := 3*(u.H+u.a+u.b)
  refine ⟨n,fun h => ?_⟩
  have t := w.normal o.p o.q o.ne o.dir (quietTrain w.toLayout o h)
  have bg : u.g ≤ u.b := by
    have := w.ord
    have := w.rest
    rcases w.init with t|t <;> omega
  have y : n ≤ n*b := Nat.le_mul_of_pos_right n (w.positive o.q)
  unfold n at *
  omega

theorem maximal (w : Level x e u) (o : Oriented x u a b) :
    ∃ n, Maximal x u a b n := by
  have freq : Frequent x u b 1 := by
    intro N
    obtain ⟨j,hj,s⟩ := w.seen o.q N
    refine ⟨j,hj,w.mark o.q s,?_⟩
    intro i hi
    obtain rfl : i=0 := by omega
    simpa using s
  have ex := Layout.noLong w o
  have nz : Nat.find ex ≠ 0 := by
    intro h
    have ne := Nat.find_spec ex
    rw [h] at ne
    exact ne freq
  obtain ⟨k,hk⟩ := Nat.exists_eq_succ_of_ne_zero nz
  have yes : Frequent x u b (k+1) :=
    Classical.byContradiction (Nat.find_min ex (m:=k) (by omega))
  have no : ¬Frequent x u b (k+2) := by rw [show k+2=Nat.find ex+1 by omega]; exact Nat.find_spec ex
  refine ⟨k,o,?_,no,quietTrain w.toLayout o yes⟩
  intro N
  unfold Frequent Often at no
  simp only [not_forall,not_exists,not_and] at no
  obtain ⟨M,bad⟩ := no
  obtain ⟨z,hz,g⟩ := yes (N+M+b+u.first+1)
  obtain ⟨r,hr,_,q⟩ := w.prev (by omega) g.1
  have ra : r=a := by
    rcases o.either hr with h|h
    · exact h
    subst r
    apply False.elim
    apply bad (z-b) (by omega)
    apply Train.cons w.toLayout o.q q
    rwa [Nat.sub_add_cancel (by omega)]
  subst r
  have z0 := w.before hr q
  rw [Nat.sub_add_cancel (by omega)] at z0
  obtain ⟨s,hs,t⟩ := w.cover _ (by omega) (g.done w.toLayout o.q)
  refine ⟨z,by omega,z0.symm,g,?_⟩
  rcases o.either hs with h|h
  · rwa [← h]
  subst s
  apply False.elim
  apply bad z (by omega)
  refine ⟨g.1,?_⟩
  intro i hi
  by_cases eq : i=k+1
  · rwa [eq]
  exact g.2 i (by omega)

theorem Maximal.noMore (m : Maximal x u a b n) (f : Layout x u)
    (g : Train x u i b (n+1)) (p : x (i-1)=u.last x b) (hi : u.first < i) :
    ¬ Alive x (u.H+n*b+2) (block x (u.H+n*b+2) (i-1)) := by
  intro live
  apply m.no
  intro N
  obtain ⟨z,hz,eq⟩ := live (N+u.first+b+1)
  have same := block_eq.mp eq.symm
  have pre := same 0 (by omega)
  have h := same.skip 1 (m:=n*b+u.H+1) (by omega)
  rw [Nat.sub_add_cancel (by omega)] at h
  have w := (g.take (show n≤n+1 by omega)).transfer f m.q (h.take (by omega))
  have y := f.readGap (by omega) m.q g.lastGap (h.skip (n*b) (by omega))
  obtain ⟨r,hr,lr,q⟩ := f.prev (by omega : u.first<z+1) w.1
  have t := f.before hr q
  rw [Nat.sub_add_cancel (by omega)] at t
  have rb : r=b := f.prevType hr m.q (t.trans (pre.symm.trans p))
  subst r
  refine ⟨z+1-b,by omega,Train.cons f m.q q ?_⟩
  rw [Nat.sub_add_cancel (by omega)]
  refine ⟨w.1,?_⟩
  intro j hj
  by_cases e : j=n
  · rwa [e]
  exact w.2 j (by omega)
end Five
end
end
