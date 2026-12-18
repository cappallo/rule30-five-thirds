module

public import FiveThirds.Counting

@[expose] public section

/-! ## Front -/

section
noncomputable section
open scoped Classical
namespace Five
set_option maxHeartbeats 1800000
set_option linter.unusedSectionVars false
variable {α : Type} [Fintype α] {x : Nat → α} {u : Data} {i j n a b m t k l r s e : Nat}

def Data.off (u : Data) := u.l-u.g
def Data.full (u : Data) (x : Nat → α) (i : Nat) :=
  if i < u.off then x (u.c u.l+i) else x (u.S+(i-u.off))

theorem Layout.tail (_f : Layout x u) (t : Nat) : x (u.S+t) = u.full x (u.off+t) := by
  simp [Data.full]
theorem Layout.offEq (f : Layout x u) : u.off+u.g=u.l := by
  have := f.rest; unfold Data.off; omega

theorem Layout.lead (f : Layout x u) (i : Nat) (hi : i<u.l+u.H) :
    u.full x i = x (u.c u.l+i) := by
  unfold Data.full
  split
  · rfl
  have := f.offEq
  have h := f.start (i-u.off) (by omega)
  rw [show u.c u.l+(u.l-u.g)+(i-u.off) = u.c u.l+i by unfold Data.off at *; omega] at h
  exact h.symm

theorem Layout.shift (f : Layout x u) (i : Nat) : u.full x (u.l+i) = x (u.first+i) := by
  rw [← f.offEq, Nat.add_assoc,← f.tail]
  simp [Data.first,Nat.add_assoc]

theorem Layout.startMatch (f : Layout x u) (v : u.ok a) (w : u.Gap x (u.first+k) a)
    (h : a=u.l) : Sharp.Match (u.full x) 0 (u.l+k) (u.l+u.H) := by
  subst a
  intro i hi
  rw [Nat.zero_add, f.lead _ hi,Nat.add_assoc,f.shift,← Nat.add_assoc]
  exact w i hi

theorem Layout.frontMarks (f : Layout x u) (v : u.ok a) (w : u.Gap x u.first a) :
    Sharp.Marks x (u.full x) u.S u.off u.l a u.a u.b u.H := by
  have pos := f.pos
  have rem := f.rest
  have off := f.offEq
  have h := f.mark v w
  have q := f.finish v w
  have start := f.head _ f.init
  have ah := (f.loop _ (.inl rfl)).close
  refine ⟨pos,f.ord,f.init,v,by omega,f.tail,?_,?_,?_,?_,?_⟩
  · intro i hi
    rw [Nat.zero_add, f.lead _ (by omega),f.shift]
    exact ((Same.symm start).trans h) i hi
  · intro i hi
    rw [f.shift,Nat.add_assoc,f.shift,← Nat.add_assoc]
    exact ((Same.symm h).trans q) i hi
  · intro e
    subst a
    simpa only [Nat.add_zero,Nat.add_comm u.H u.l] using f.startMatch (k:=0) v w rfl
  · intro i hi
    rw [Nat.zero_add,f.lead _ (by omega),f.lead _ (by omega),
      ← start i (by omega),← start (u.a+i) (by omega),← Nat.add_assoc]
    exact ah i (by omega)
  · intro i hi
    rw [f.shift,Nat.add_assoc,f.shift,← h i (by omega),
      ← h (u.a+i) (by omega),← Nat.add_assoc]
    exact ah i (by omega)

theorem Layout.third (f : Layout x u) (v : u.ok a) (w : u.Gap x u.first a)
    (ne : u.l≠a) : Sharp.Third (u.full x) u.l a u.H := by
  obtain ⟨r,hr,g⟩ := f.cover _ (by omega) (f.finish v w)
  have h := f.init
  have alt : r=u.l ∨ r=a := by unfold Data.ok at h v hr; omega
  rcases alt with e|e
  · exact .inl (f.startMatch hr g e)
  subst r
  right
  intro i hi
  rw [f.shift,Nat.add_assoc,f.shift,← Nat.add_assoc]
  exact ((Same.symm w).trans g) i hi

/-- The first mark either starts late or has a long short return.
If both were small, its period a would give two long repetitions
near the partial gap, forcing both parts of that gap to be almost H. -/
theorem firstLevel (del : Delayed x) (low : Ceiling x) :
    ∃ e u, Level x e u := by
  obtain ⟨b,B,rate⟩ := show Ceiling x from low
  let e := b+20
  obtain ⟨E,sh⟩ := shifted del
  obtain ⟨L,ll⟩ := lateMatch del (e+1)
  obtain ⟨N,nn⟩ := del (e+1)
  obtain ⟨K,kk⟩ := largeExcess del (2*e)
  let M := B+N+2*K+20*(L+E+e+1)
  have up : ∀ n, M ≤ n → 3*p x n+16 < 5*n+3*e := by
    intro n l
    have := rate n (by unfold M at l;omega)
    unfold e; omega
  obtain ⟨u,f,hn,pa,r,t⟩ := init del low e M up
  have le := recurrent_le x u.H
  have tot := f.total
  have ord := f.ord
  have init0 := f.init
  obtain ⟨y,hy,g⟩ := f.cover _ (le_refl _) f.beginMark
  have z := f.frontMarks hy g
  have rem := f.offEq
  have apos := f.pos
  have lr := sharper z.tail sh (by omega) z.perLeft
  have rr := sharper z.tail sh (by omega) z.perRight
  have tmp := up u.H hn
  have l : L ≤ u.S+u.a := by
    unfold M at hn
    unfold Data.ok at init0
    omega
  have be := kk z (f.third hy g) tot sh ((Nat.add_comm _ _).trans rem) (by unfold M at hn; omega)
  refine ⟨e,u,f,fun n h => up n (by omega),initialReserve del f r,
    Paid.mono pa (by omega),?_,by omega,?_,Or.inr t⟩
  · intro i j n h w big
    rcases big with large | large
    · have := ll i j n (by omega) h w
      omega
    have := nn n i j (by unfold M at hn;omega) h w
    omega
  have := f.pos
  omega

theorem Level.offset (f : Level x e u) {y : Nat → α} {i j n : Nat}
    (tail : ∀ t, x (u.S+t) = y (u.off+t))
    (gap : i+u.a ≤ j) (m : Sharp.Match y i j n) :
    n + u.off + e < u.S+j+2*(u.off-i) := by
  let d := u.off-i
  have := f.pos
  have cmp : Same x (u.S+(i+d-u.off)) (u.S+(j+d-u.off)) (n-d) := by
    intro t ht
    rw [Nat.add_assoc, Nat.add_assoc, tail, tail]
    rw [show u.off+(i+d-u.off+t)=i+(d+t) by omega,
        show u.off+(j+d-u.off+t)=j+(d+t) by omega]
    exact m _ (by omega)
  have h := f.safe _ _ _ (by omega) cmp (.inl (by omega))
  omega

structure Pos (u : Data) (e y : Nat) : Prop where
  lower : u.b < 2*u.W e
  size : u.g < u.W e + u.a
  trim : u.a+u.b+u.g < u.W e+2*u.l
  period : u.b < u.W e+u.g+u.a
  same : u.l=y → u.a+u.b+u.g < u.W e+u.l
  mixed : u.l≠y → u.l < u.W e+u.g ∧ (u.g < u.W e ∨ u.a+u.b < u.W e+u.g)
  pay : u.a+u.b < 3*u.W e+u.g

theorem Level.position (f : Level x e u) (v : u.ok a) (w : u.Gap x u.first a) :
    Pos u e a := by
  have z := f.frontMarks v w
  have d := f.third v w
  have rem := f.offEq
  have tot := f.total
  have h := f.rest
  unfold Data.ok at v
  have l := f.init
  unfold Data.ok at l
  have pos := f.pos
  have ord := f.ord
  have enough := f.enough
  have m1 := f.offset z.tail (by omega) z.left
  have m2 := f.offset z.tail (by omega) z.right
  have m3 := f.offset z.tail (by omega) z.perLeft
  have m4 := f.offset z.tail (by omega) z.perRight
  by_cases eq : u.l = a
  · have := f.offset z.tail (by omega) (z.extend eq)
    constructor <;> unfold Data.W <;> omega
  rcases d eq with pq|qq
  · have := f.offset z.tail (by omega) pq
    constructor <;> unfold Data.W <;> omega
  · have := f.offset z.tail (by omega) qq
    constructor <;> unfold Data.W <;> omega

theorem Level.firstPos (f : Level x e u) : ∃ y, u.ok y ∧ u.Gap x u.first y ∧ Pos u e y := by
  obtain ⟨y,hy,g⟩ := f.cover _ (by omega) f.beginMark
  exact ⟨y,hy,g,f.position hy g⟩
end Five
end
end

/-! ## Exceptions -/

section
open Finset
open scoped Classical
noncomputable section
namespace Five
set_option maxHeartbeats 1900000
set_option linter.unusedSectionVars false
variable {α : Type} [Fintype α] {x : Nat → α} {u : Data} {i j n a b m t k l r s e : Nat}

def Regular (x : Nat → α) (u : Data) (a b n : Nat) :=
  ∀ k, 0<k → k≤n → ¬Common x u a b k

theorem Layout.preLetter (f : Layout x u) : x (u.first-1)=u.last x u.l := by
  have p := f.rest
  have z := f.start (u.g-1) (by omega)
  unfold Data.first Data.last
  rw [show u.c u.l+(u.l-u.g)+(u.g-1)=u.c u.l+(u.l-1) by omega,
      show u.S+(u.g-1)=u.S+u.g-1 by omega] at z
  exact z.symm

theorem Stop.carry (f : Layout x u) (o : Oriented x u a b)
    (st : Stop x u a b i k) (hi : 0<i)
    (q : Alive x (u.H+k*b+2) (block x (u.H+k*b+2) (i-1))) :
    Common x u a b k := by
  intro N
  obtain ⟨j,hj,w⟩ := q (N+u.first)
  have eq := block_eq.mp w.symm
  have pre := eq 0 (by omega)
  have h := eq.skip 1 (m:=k*b+u.H+1) (by omega)
  rw [Nat.sub_add_cancel hi] at h
  exact ⟨j+1,by omega,pre.symm.trans st.1,
    st.2.1.transfer f o.q (h.take (by omega)),
    f.readGap (by omega) o.p st.2.2 (h.skip (k*b) (by omega))⟩

theorem Layout.visiblePrevious (f : Layout x u) (r : u.ok b)
    (h : u.first < i) (m : u.Mark x i) (p : x (i-1)=u.last x b) :
    u.first+b ≤ i ∧ u.Gap x (i-b) b := by
  obtain ⟨s,hs,l,g⟩ := f.prev h m
  have e := f.before hs g
  rw [Nat.sub_add_cancel (by omega)] at e
  obtain rfl := f.prevType hs r (e.trans p)
  exact ⟨l,g⟩

theorem Maximal.noFull (q : Maximal x u a b n) (f : Level x e u)
    (lt : u.first < i) (prev : x (i-1)=u.last x b) (tr : Train x u i b (n+1)) : False := by
  have p := f.positive q.p
  have r := f.positive q.q
  have sum := q.sum
  have tot := f.total
  obtain ⟨y,hy,gy,pos⟩ := f.firstPos
  have lo := pos.lower
  obtain ⟨l,g⟩ := f.visiblePrevious q.q lt tr.1 prev
  have z : Failed x u (i-u.S) (n*b) := by
    have hi : u.S+u.g < i := lt
    refine ⟨by omega,?_⟩
    rw [Nat.add_sub_cancel' (by omega)]
    exact q.noMore f.toLayout tr prev lt
  have cost := f.fail q.p q.q q.ne q.dir q.quiet z (by omega)
  have run := Train.cons f.toLayout q.q g
    (show Train x u (i-b+b) b n by rw [Nat.sub_add_cancel (by omega)]; exact tr.take (by omega))
  have match0 := Train.same f.toLayout q.q run tr
  have bound := f.safe _ _ _ (by omega) match0 (.inr (by omega))
  rw [Nat.succ_mul] at bound
  have := f.ord
  have := q.p
  have := q.q
  unfold Data.ok at *
  unfold Data.W at lo cost
  omega

theorem Maximal.trainBound (q : Maximal x u a b n) (f : Level x e u)
    (hi : u.first≤i) (h : Train x u i b k) : k ≤ n+1 := by
  by_contra bad
  have t := h.take (show n+2≤k by omega)
  have := f.positive q.q
  exact q.noFull f (by omega : u.first<i+b) (f.before q.q t.begin).symm (t.rest f.toLayout q.q)

theorem Maximal.shortCost (q : Maximal x u a b n) (reg : Regular x u a b n)
    (f : Level x e u) (hi : u.first≤i) (st : Stop x u a b i k)
    (p : 0<k) (l : k≤n) :
    3*(u.W e+n*b)+(i-u.S) < 2*max u.b (u.H+n*b) ∧
    a+(k-1)*b < u.W e + (i-u.S) := by
  have h := f.rest
  have ir : u.S+u.g ≤ i := hi
  have fail : Failed x u (i-u.S) (k*b) := by
    refine ⟨by omega,?_⟩
    rw [Nat.add_sub_cancel' (by omega)]
    exact fun v => reg k p l (st.carry f.toLayout q.toOriented (by omega) v)
  refine ⟨f.fail q.p q.q q.ne q.dir q.quiet fail (Nat.mul_le_mul_right b l),?_⟩
  cases k with
  | zero => omega
  | succ k =>
    have match0 := Train.same f.toLayout q.q (st.2.1.take (show k ≤ k+1 by omega))
      (st.2.1.rest f.toLayout q.q)
    have := f.positive q.q
    have bound := f.safe _ _ _ (by omega) match0 (.inr (by omega))
    have := f.total
    have := q.sum
    simp only [Nat.add_sub_cancel]
    unfold Data.W
    omega

theorem Maximal.fullRuns (q : Maximal x u a b n) (reg : Regular x u a b n)
    (f : Level x e u) (hi : u.first<i) (st : Stop x u a b i k) : k=0 ∨ k=n+1 := by
  have hi' : u.S+u.g < i := hi
  have l := q.trainBound f (by omega) st.2.1
  obtain ⟨y,hy,gy,pos⟩ := f.firstPos
  have pay := pos.pay
  have lower := pos.lower
  by_contra bad
  obtain ⟨cost,lb⟩ := q.shortCost reg f (by omega) st (by omega) (by omega)
  have z : u.S+u.g+a ≤ i := (f.visiblePrevious q.p hi st.2.1.1 st.1).1
  have t := f.total
  have := q.sum
  have ml : b ≤ n*b := Nat.le_mul_of_pos_left _ (by omega)
  omega

theorem Maximal.recode (q : Maximal x u a b n) (reg : Regular x u a b n)
    (f : Level x e u) (hi : u.first≤i) (g : u.Gap x i a) :
    Stop x u a b (i+a) 0 ∨ Stop x u a b (i+a) (n+1) := by
  have p := f.positive q.p
  obtain ⟨k,tr,s⟩ := f.reaches q.toOriented (by omega) (f.finish q.p g)
  have st : Stop x u a b (i+a) k := ⟨(f.before q.p g).symm,tr,s⟩
  rcases q.fullRuns reg f (by omega) st with h|h
  · exact .inl (h ▸ st)
  · exact .inr (h ▸ st)
end Five
end
end

/-! ## Course -/

section
open Finset
open scoped Classical
noncomputable section
namespace Five
set_option maxHeartbeats 1800000
set_option linter.unusedSectionVars false
variable {α : Type} [Fintype α] {x : Nat → α} {u : Data} {i j n a b m t k l r s e : Nat}

structure Course (x : Nat → α) (u : Data) (a b k i : Nat) : Prop where
  head : u.Gap x i a
  run : Train x u (i+a) b k
  endP : u.Gap x (i+a+k*b) a

theorem Course.same (f : Layout x u) (o : Oriented x u a b)
    (p : Course x u a b k i) (q : Course x u a b k j) :
    Same x i j (a+k*b+(a+u.H)) := by
  rw [Nat.add_assoc]
  apply (Same.take ((Same.symm p.head).trans q.head) (m:=a) (by omega)).join
  exact ((p.run.same f o.q q.run).take (m:=k*b) (by omega)).join
    ((Same.symm p.endP).trans q.endP)

theorem Course.loop (f : Layout x u) (o : Oriented x u a b)
    (p : Course x u a b k i) : Loop x (a+u.H) i (a+k*b) := by
  have pa := f.positive o.p
  have pb := f.positive o.q
  refine ⟨by omega,?_,?_⟩
  · rw [← Nat.add_assoc]
    exact (Same.symm p.head).trans p.endP
  intro d hd le q
  by_cases small : d<a
  · exact ((f.loop a o.p).transfer p.head).gap d hd small (q.take (by omega))
  let j := (d-a)/b
  have low : j*b ≤ d-a := Nat.div_mul_le_self _ _
  have high : d-a<j*b+b := by
    have := Nat.mod_lt (d-a) pb
    have h := Nat.mod_add_div (d-a) b
    rw [Nat.mul_comm] at h
    unfold j; omega
  have lt : j<k := by
    by_contra z
    have := Nat.mul_le_mul_right b (Nat.le_of_not_lt z)
    omega
  have g := p.run.2 j lt
  have alt : u.Gap x (i+d) a := Same.trans p.head q
  by_cases same : i+a+j*b=i+d
  · rw [same] at g
    exact o.ne (f.gapUnique o.p o.q alt g)
  have no := ((f.loop b o.q).transfer g).gap (d-a-j*b) (by omega) (by omega)
  rw [show i+a+j*b+(d-a-j*b)=i+d by omega] at no
  exact no ((Same.symm (f.mark o.q g)).trans (f.mark o.p alt))

theorem Common.course (freq : Common x u a b k) (f : Layout x u) (o : Oriented x u a b) :
    ∃ i, Course x u a b k i ∧ Alive x (a+k*b+(a+u.H)) (block x (a+k*b+(a+u.H)) i) := by
  obtain ⟨N,hN⟩ := late x (a+k*b+(a+u.H))
  obtain ⟨j,hj,p,t,s⟩ := freq (N+u.first+a+1)
  obtain ⟨v,head⟩ := f.visiblePrevious o.p (by omega) t.1 p
  refine ⟨j-a,⟨head,?_,?_⟩,hN _ (by omega)⟩ <;> rwa [Nat.sub_add_cancel (by omega)]

structure PairCourses (x : Nat → α) (u : Data) (a b n i j : Nat) : Prop where
  short : Course x u a b 0 i
  long : Course x u a b (n+1) j
  aliveS : Alive x (a+(a+u.H)) (block x (a+(a+u.H)) i)
  aliveL : Alive x (a+(n+1)*b+(a+u.H)) (block x (a+(n+1)*b+(a+u.H)) j)

theorem Maximal.courses (q : Maximal x u a b n) (f : Layout x u) :
    ∃ i j, PairCourses x u a b n i j := by
  obtain ⟨i,h,r⟩ := (q.pp f).course f q.toOriented
  obtain ⟨j,t,s⟩ := q.yes.course f q.toOriented
  rw [Nat.zero_mul, Nat.add_zero] at r
  exact ⟨i,j,h,t,r,s⟩

def regroup (u : Data) (a b n i j S l g : Nat) : Data :=
  ⟨a+u.H,a,a+(n+1)*b,fun r => if r=a then i else j,S,l,g⟩

theorem buildLayout (w : Level x e u) (q : Maximal x u a b n)
    (reg : Regular x u a b n) (c : PairCourses x u a b n i j)
    (v : Data) (shape : v=regroup u a b n i j v.S v.l v.g)
    (next : u.first ≤ v.first)
    (init : v.ok v.l) (rest : 0<v.g ∧ v.g≤v.l)
    (start : Same x (v.c v.l+(v.l-v.g)) v.S (v.g+v.H)) :
    Layout x v ∧ SuffixStep x u v a := by
  have pa := w.positive q.p
  have pb := w.positive q.q
  have npos : 0 < (n+1)*b := Nat.mul_pos (Nat.succ_pos n) pb
  have A : v.a=a := congrArg Data.a shape
  have B : v.b=a+(n+1)*b := congrArg Data.b shape
  have H : v.H=a+u.H := congrArg Data.H shape
  have ci : v.c v.a=i := by rw [shape]; simp [regroup]
  have cj : v.c v.b=j := by rw [shape]; simp only [regroup,ite_eq_right (by omega : a+(n+1)*b≠a)]
  have same := (Same.symm c.short.head).trans c.long.head
  have firstP : u.Gap x (i+a) a := by simpa only [Nat.zero_mul,Nat.add_zero] using c.short.endP
  have afterP := c.long.run.begin
  have lastQ := c.long.run.lastGap
  have suff : SuffixStep x u v a := by
    refine ⟨by omega,?_,?_⟩
    · rw [ci,show v.H-u.H=a by omega]
      exact w.finish q.p c.short.head
    rw [ci,show i+(v.H-u.H-1)=i+a-1 by omega]
    exact (w.before q.p c.short.head).symm
  refine ⟨⟨by omega,by omega,by omega,?_,?_,?_,?_,?_,init,rest,start,?_⟩,suff⟩
  · unfold Data.last
    rw [ci,cj,A,B,show i+(a-1)=i+a-1 by omega,
      show j+(a+(n+1)*b-1)=j+a+n*b+b-1 by rw [Nat.succ_mul];omega,
      ← w.before q.p c.short.head,← w.before q.q lastQ]
    exact fun eq => q.ne (w.prevType q.p q.q eq)
  · unfold Data.after
    rw [ci,cj,H,← Nat.add_assoc,← Nat.add_assoc]
    exact gapNe w.toLayout q.toOriented firstP afterP
  · intro r h
    unfold Data.Mark
    rcases h with z|z
    · rw [z]; exact Same.refl _ _ _
    rw [z,ci,cj,H]; exact same
  · intro r h
    rcases h with z|z
    · rw [z,ci,A,H]
      simpa only [Nat.zero_mul,Nat.add_zero] using c.short.loop w.toLayout q.toOriented
    rw [z,cj,B,H]
    exact c.long.loop w.toLayout q.toOriented
  · intro r h
    rcases h with z|z
    · rw [z,ci,A,H]; exact c.aliveS
    rw [z,cj,B,H]; exact c.aliveL
  · intro z hz mz
    unfold Data.Mark at mz
    rw [ci,H] at mz
    have p : u.Gap x z a := Same.trans c.short.head mz
    rcases q.recode reg w (by omega) p with stop|stop
    · refine ⟨v.a,.inl rfl,?_⟩
      unfold Data.Gap
      rw [ci,A,H]
      simpa only [Nat.zero_mul,Nat.add_zero] using c.short.same w.toLayout q.toOriented (j:=z) ⟨p,stop.2.1,stop.2.2⟩
    · refine ⟨v.b,.inr rfl,?_⟩
      unfold Data.Gap
      rw [cj,B,H]
      exact c.long.same w.toLayout q.toOriented (j:=z) ⟨p,stop.2.1,stop.2.2⟩
end Five
end
end

/-! ## Prefix -/

section
open scoped Classical
noncomputable section
namespace Five
set_option maxHeartbeats 1500000
set_option linter.unusedSectionVars false
variable {α : Type} [Fintype α] {x : Nat → α} {u : Data} {i j n a b m t k l r s e z g : Nat}

structure Rest (x : Nat → α) (u : Data) (a b k i : Nat) : Prop where
  train : Train x u i b k
  last : u.Gap x (i+k*b) a

theorem Rest.same (f : Layout x u) (o : Oriented x u a b)
    (p : Rest x u a b k i) (q : Rest x u a b k j) : Same x i j (k*b+(a+u.H)) :=
  ((p.train.same f o.q q.train).take (m:=k*b) (by omega)).join ((Same.symm p.last).trans q.last)

theorem Rest.zero (f : Layout x u) (h : u.ok a) (g : u.Gap x i a) (b : Nat) :
    Rest x u a b 0 i :=
  ⟨⟨f.mark h g,by simp⟩,by simpa only [Nat.zero_mul,Nat.add_zero] using g⟩

theorem Rest.skip (f : Layout x u) (o : Oriented x u a b)
    (p : Rest x u a b n i) (h : m+k=n) :
    Rest x u a b k (i+m*b) := by
  refine ⟨⟨(p.train.take (show m≤n by omega)).done f o.q,?_⟩,?_⟩
  · intro t ht
    rw [Nat.add_assoc,← Nat.add_mul]
    exact p.train.2 _ (by omega)
  rw [Nat.add_assoc,← Nat.add_mul,h]
  exact p.last

theorem Restore (f : Layout x u) (o : Oriented x u a b)
    (p : u.Gap x i r) (pg : g≤r)
    (source : Rest x u a b k (i+r))
    (copy : Same x (u.c r+(r-g)) z (g+u.H))
    (target : Rest x u a b k (z+g)) :
    Same x (i+(r-g)) z (g+k*b+(a+u.H)) := by
  rw [Nat.add_assoc g]
  have h := (Same.symm p).skip (r-g) (m:=g) (by omega)
  apply (h.trans (copy.take (by omega))).join
  rw [show i+(r-g)+g=i+r by omega]
  exact source.same f o target

theorem Course.restoreP (f : Layout x u) (o : Oriented x u a b)
    (p : Course x u a b k i) (l : u.l=a)
    (target : Rest x u a b k u.first) :
    Same x (i+(a+k*b-(u.g+k*b))) u.S (u.g+k*b+(a+u.H)) := by
  have t := f.rest
  have st := f.start
  rw [l] at st
  rw [show a+k*b-(u.g+k*b)=a-u.g by omega]
  exact Restore f o p.head (by omega) ⟨p.run,p.endP⟩ st target

theorem Course.restoreQ (f : Layout x u) (o : Oriented x u a b)
    (p : Course x u a b (n+1) i) (le : k≤n) (r : g≤b)
    (copy : Same x (u.c b+(b-g)) z (g+u.H))
    (target : Rest x u a b k (z+g)) :
    Same x (i+(a+(n+1)*b-(g+k*b))) z (g+k*b+(a+u.H)) := by
  let m := n-k
  have hs : Rest x u a b (n+1) (i+a) := ⟨p.run,p.endP⟩
  have tail := hs.skip f o (show m+1+k=n+1 by unfold m;omega)
  rw [Nat.succ_mul,← Nat.add_assoc] at tail
  have eq : m*b+k*b=n*b := by rw [← Nat.add_mul,show m+k=n by unfold m; omega]
  rw [show i+(a+(n+1)*b-(g+k*b))=i+a+m*b+(b-g) by rw [Nat.succ_mul]; omega]
  exact Restore f o (p.run.2 m (by unfold m; omega)) r tail copy target

theorem Course.jump (f : Layout x u) (o : Oriented x u a b)
    (p : Course x u a b (n+1) i) (gb : u.Gap x u.first b) (ga : u.Gap x (u.first+b) a) :
    Same x (i+(a+(n+1)*b-b)) u.first (b+(a+u.H)) := by
  have := p.restoreQ f o (k:=0) (g:=b) (z:=u.first) (by omega) (by omega)
    (by simpa [Data.Gap] using gb) (Rest.zero f o.p ga b)
  simpa only [Nat.zero_mul,Nat.add_zero] using this

theorem runMatch (w : Level x e u) (q : Oriented x u a b)
    (h : Train x u u.first b (k+1)) :
    a+k*b < u.W e+u.g := by
  have b0 := w.positive q.q
  have m := Train.same w.toLayout q.q (h.take (show k≤k+1 by omega)) (h.rest w.toLayout q.q)
  have := w.safe _ _ _ (by omega) m (.inr (by omega))
  have := w.total
  have := q.sum
  unfold Data.W Data.first at *
  omega

theorem partialMatch (w : Level x e u) (q : Oriented x u a b)
    (l : u.l=b) (h : Train x u u.first b (k+1)) :
    a+u.g+k*b < u.W e := by
  have p := w.positive q.q
  have t := w.rest
  have s := w.start
  rw [l] at s
  have m := (Same.symm s).trans (Same.skip h.begin (b-u.g) (m:=u.g+u.H) (by omega))
  have next := Train.same w.toLayout q.q (h.take (show k≤k+1 by omega)) (h.rest w.toLayout q.q)
  have full : Same x u.S (u.S+b) (u.g+(k*b+u.H)) := by
    rw [show u.S+b=u.first+(b-u.g) by unfold Data.first; omega]
    apply (m.take (m:=u.g) (by omega)).join
    rw [show u.first+(b-u.g)+u.g=u.first+b by omega]
    exact next
  have := w.safe _ _ _ (by omega) full (.inr (by omega))
  have := w.total
  have := q.sum
  unfold Data.W
  omega
end Five
end
end

/-! ## Advance -/

section
open scoped Classical
noncomputable section
namespace Five
set_option maxHeartbeats 2400000
set_option linter.unusedSectionVars false
variable {α : Type} [Fintype α] {x : Nat → α} {u v : Data} {i j n a b m t k l r s e z g : Nat}

/-- Description of the first return after a regrouping. The four plain
cases and two moved cases retain the actual initial symbols. -/
inductive Change (x : Nat → α) (u v : Data) (a b L e : Nat) : Prop
  | pp (h : u.l=a) (y : u.Gap x u.first a) (s : v.S=u.S)
      (l : v.l=v.a) (t : v.g=u.g)
  | pq (h : u.l=a) (y : u.Gap x u.first b) (s : v.S=u.S)
      (l : v.l=v.b) (t : v.g=u.g+b+L) (extra : a+L<u.W e+u.g)
  | qp (h : u.l=b) (y : u.Gap x u.first a) (s : v.S=u.S)
      (l : v.l=v.b) (t : v.g=u.g)
  | qq (h : u.l=b) (y : u.Gap x u.first b) (s : v.S=u.S)
      (l : v.l=v.b) (t : u.g+b≤v.g ∧ v.g≤u.g+L) (extra : a+v.g<u.W e+b)
  | jump (h : u.l=b) (y : u.Gap x u.first b) (s : v.S=u.first)
      (l : v.l=v.b) (t : v.g=b) (zero : L=0) (fail : Failed x u u.g 0)
  | move (h : u.l=a) (y : u.Gap x u.first b) (s : v.S=u.first)
      (l : v.l=v.b) (t : v.g=b) (one : L=b) (fail : Failed x u u.g b)
      (ge : u.g<u.W e) (four : v.Gap x v.first v.b → u.g+b<u.W e)

structure Chosen (x : Nat → α) (e : Nat) (u v : Data) (a b n i j : Nat) : Prop where
  shape : v=regroup u a b n i j v.S v.l v.g
  next : u.first ≤ v.first
  init : v.ok v.l
  rest : 0<v.g ∧ v.g≤v.l
  start : Same x (v.c v.l+(v.l-v.g)) v.S (v.g+v.H)
  act : Change x u v a b (n*b) e

theorem sameFirst (w : Level x e u) (q : Maximal x u a b n) (c : PairCourses x u a b n i j)
    (l : u.l=a) (r : Rest x u a b k u.first) (eq : k=0 ∨ k=n+1) :
    ∃ v, Chosen x e u v a b n i j := by
  have rem := w.rest
  have pb := w.positive q.q
  have more : 0 < (n+1)*b := Nat.mul_pos (by omega) pb
  rcases eq with eq|eq
  · subst k
    let v := regroup u a b n i j u.S a u.g
    have t := c.short.restoreP w.toLayout q.toOriented l r
    simp only [Nat.zero_mul,Nat.add_zero] at t
    have y : u.Gap x u.first a := by simpa only [Nat.zero_mul,Nat.add_zero] using r.last
    refine ⟨v,rfl,Nat.le_refl _,.inl rfl,⟨rem.1,by change u.g≤a; omega⟩,?_,.pp l y rfl rfl rfl⟩
    simpa [v,regroup] using t
  subst k
  let v := regroup u a b n i j u.S (a+(n+1)*b) (u.g+(n+1)*b)
  have t := c.long.restoreP w.toLayout q.toOriented l r
  have y := r.train.begin
  have s := runMatch w q.toOriented r.train
  refine ⟨v,rfl,?_,.inr rfl,?_,?_,.pq l y rfl rfl ?_ s⟩
  · unfold v Data.first regroup; dsimp; omega
  · dsimp [v,regroup]; omega
  · simpa only [v,regroup,ite_eq_right (by omega : a+(n+1)*b≠a)] using t
  · change u.g+(n+1)*b=u.g+b+n*b
    rw [Nat.succ_mul]; omega

theorem qFirst (w : Level x e u) (q : Maximal x u a b n) (c : PairCourses x u a b n i j)
    (l : u.l=b) (r : Rest x u a b k u.first) (le : k≤n) :
    ∃ v, Chosen x e u v a b n i j := by
  have rem := w.rest
  have pb := w.positive q.q
  have more : 0 < (n+1)*b := Nat.mul_pos (by omega) pb
  have ml := Nat.mul_le_mul_right b le
  have st := w.start
  rw [l] at st
  let v := regroup u a b n i j u.S (a+(n+1)*b) (u.g+k*b)
  have t := c.long.restoreQ w.toLayout q.toOriented le (by omega : u.g≤b) st r
  refine ⟨v,rfl,?_,.inr rfl,?_,?_,?_⟩
  · dsimp [v,regroup,Data.first]; omega
  · dsimp [v,regroup]; rw [Nat.succ_mul]; omega
  · simpa only [v,regroup,ite_eq_right (by omega : a+(n+1)*b≠a)] using t
  cases k with
  | zero =>
    have y : u.Gap x u.first a := by simpa only [Nat.zero_mul,Nat.add_zero] using r.last
    exact .qp l y rfl rfl (by simp [v,regroup])
  | succ k =>
    have e' := partialMatch w q.toOriented l r.train
    refine .qq l r.train.begin rfl rfl ?_ ?_
    · dsimp only [v,regroup]; rw [Nat.succ_mul] at ml ⊢; omega
    · dsimp only [v,regroup]; rw [Nat.succ_mul]; omega

theorem shiftFirst (w : Level x e u) (q : Maximal x u a b n) (c : PairCourses x u a b n i j)
    (y : u.Gap x u.first b) (z : u.Gap x (u.first+b) a)
    (kind : (u.l=b ∧ n=0 ∧ Failed x u u.g 0) ∨
      (u.l=a ∧ n=1 ∧ Failed x u u.g b)) :
    ∃ v, Chosen x e u v a b n i j := by
  have pa := w.positive q.p
  have pb := w.positive q.q
  have more : 0 < (n+1)*b := Nat.mul_pos (by omega) pb
  let v := regroup u a b n i j u.first (a+(n+1)*b) b
  have cj : v.c v.b=j := by dsimp only [v,regroup]; rw [ite_eq_right (by omega)]
  refine ⟨v,rfl,?_,.inr rfl,?_,?_,?_⟩
  · change u.first ≤ u.first+b; omega
  · change 0<b ∧ b≤a+(n+1)*b; rw [Nat.succ_mul]; omega
  · change Same x (v.c v.b+(a+(n+1)*b-b)) u.first (b+(a+u.H))
    rw [cj]; exact c.long.jump w.toLayout q.toOriented y z
  rcases kind with ⟨l,hn,fl⟩|⟨l,hn,fl⟩
  · exact .jump l y rfl rfl rfl (by rw [hn,Nat.zero_mul]) fl
  have start := w.start
  rw [l] at start
  have cmp : Same x u.S (u.S+(a+b)) (u.g+u.H) := by
    have t := start.symm.trans (Same.skip z (a-u.g) (by have := w.rest;omega))
    rwa [show u.first+b+(a-u.g)=u.S+(a+b) by have := w.rest;unfold Data.first;omega] at t
  have eq := q.sum
  have tot := w.total
  refine .move l y rfl rfl rfl (by rw [hn,Nat.one_mul]) fl ?_ ?_
  · have := w.safe _ _ _ (by omega) cmp (.inr (by omega))
    unfold Data.W;omega
  intro next
  change Same x (v.c v.b) (u.first+b) (a+(n+1)*b+(a+u.H)) at next
  rw [cj] at next
  have q' : u.Gap x (u.first+b+a) b := Same.trans c.long.run.begin
    (next.skip a (by rw [Nat.succ_mul]; omega))
  have copy := ((Same.symm y).trans q')
  have big : Same x u.S (u.S+(a+b)) (u.g+(b+u.H)) := by
    apply (cmp.take (m:=u.g) (by omega)).join
    rw [show u.S+(a+b)+u.g=u.first+b+a by unfold Data.first;omega]
    exact copy
  have := w.safe _ _ _ (by omega) big (.inr (by omega))
  unfold Data.W;omega
end Five
end
end

/-! ## SelectRun -/

section
open scoped Classical
noncomputable section
namespace Five
set_option maxHeartbeats 2400000
set_option linter.unusedSectionVars false
variable {α : Type} [Fintype α] {x : Nat → α} {u v : Data} {i j n a b m t k l r s e z g : Nat}

theorem Maximal.noMoreFront (m : Maximal x u a b n) (f : Layout x u)
    (g : Train x u i b (n+1)) (p : x (i-1)=u.last x b) (hi : 0 < i) :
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


theorem chooseFront (w : Level x e u) (q : Maximal x u a b n) (reg : Regular x u a b n)
    (c : PairCourses x u a b n i j) : ∃ v, Chosen x e u v a b n i j := by
  obtain ⟨k,tr,ga⟩ := w.reaches q.toOriented (Nat.le_refl _) w.beginMark
  have r : Rest x u a b k u.first := ⟨tr,ga⟩
  have le := q.trainBound w (Nat.le_refl _) tr
  have p := w.preLetter
  have h := w.rest
  have pos : 0<u.first := by unfold Data.first;omega
  have room := w.room
  have sum := q.sum
  have tot := w.total
  have pb := w.positive q.q
  rcases q.either w.init with l|l
  · by_cases ok : k=0 ∨ k=n+1
    · exact sameFirst w q c l r ok
    rw [l] at p
    have st : Stop x u a b u.first k := ⟨p,tr,ga⟩
    obtain ⟨cost,low⟩ := q.shortCost reg w (Nat.le_refl _) st (by omega) (by omega)
    rw [Data.first,Nat.add_sub_cancel_left] at cost low
    have bound := Nat.le_mul_of_pos_left b (show 0<n by omega)
    obtain ⟨_,_,_,ps⟩ := w.firstPos
    have := ps.lower
    have nn : n=1 := by
      by_contra bad
      have := Nat.mul_le_mul_right b (show 2≤n by omega)
      have := w.ord
      have := q.p
      have := q.q
      unfold Data.ok at *
      omega
    have ke : k=1 := by omega
    subst k
    rw [Nat.one_mul] at ga
    have fail : Failed x u u.g b := by
      refine ⟨by omega, fun live => reg 1 (by omega) (by omega) ?_⟩
      apply st.carry w.toLayout q.toOriented pos
      rwa [Nat.one_mul]
    exact shiftFirst w q c tr.begin ga (.inr ⟨l,nn,fail⟩)
  by_cases le' : k≤n
  · exact qFirst w q c l r le'
  obtain rfl : k=n+1 := by omega
  have cmp := partialMatch w q.toOriented l tr
  have nn : n=0 := by
    by_contra bad
    have := Nat.le_mul_of_pos_left b (show 0<n by omega)
    omega
  subst n
  rw [l] at p
  have no := q.noMoreFront w.toLayout tr p pos
  rw [Nat.zero_mul] at no
  rw [Nat.one_mul] at ga
  exact shiftFirst w q c tr.begin ga (.inl ⟨l,rfl,by exact ⟨by omega,no⟩⟩)
end Five
end
end

/-! ## Upgrade -/

section
open scoped Classical
noncomputable section
namespace Five
set_option maxHeartbeats 2400000
set_option linter.unusedSectionVars false
variable {α : Type} [Fintype α] {x : Nat → α} {u v : Data} {i j n a b m t k l r s e z g : Nat}

structure Step (x : Nat → α) (e : Nat) (u v : Data) (a b n : Nat) : Prop where
  q : Maximal x u a b n
  act : Change x u v a b (n*b) e
  H : v.H=a+u.H
  A : v.a=a
  B : v.b=u.a+u.b+n*b
  D : v.D=u.D+n*b
  lev : Level x e v
  tight : v.W e<v.b

theorem upgrade (w : Level x e u) (q : Maximal x u a b n) (reg : Regular x u a b n) :
    ∃ v, Step x e u v a b n := by
  obtain ⟨i,j,c⟩ := q.courses w.toLayout
  obtain ⟨v,z⟩ := chooseFront w q reg c
  obtain ⟨f,sf⟩ := buildLayout w q reg c v z.shape z.next z.init z.rest z.start
  have H : v.H=a+u.H := congrArg Data.H z.shape
  have A : v.a=a := congrArg Data.a z.shape
  have B : v.b=a+(n+1)*b := congrArg Data.b z.shape
  rw [Nat.succ_mul] at B
  have ur := w.total
  have vr := f.total
  have sm := q.sum
  have D : v.D=u.D+n*b := by omega
  have enough := w.enough
  have lS : u.S ≤ v.S := by
    cases z.act <;> unfold Data.first at * <;> omega
  have la : u.a ≤ v.a := by
    have := q.p
    have := w.ord
    unfold Data.ok at *
    omega
  have paid : Paid x v.S (v.H+v.g+2) ∧ v.W e<v.b := by
    have same (h : v.S=u.S) (t : u.g≤v.g) :
        Paid x v.S (v.H+v.g+2) ∧ v.W e<v.b := by
      have := w.room
      rw [h]
      exact ⟨w.past.mono (by omega),by unfold Data.W at *;omega⟩
    cases z.act with
    | pp _ _ h _ t | pq _ _ h _ t _ | qp _ _ h _ t | qq _ _ h _ t _ => exact same h (by omega)
    | jump l y h _ t zero fail =>
      have ps := w.position q.q y
      have lo := ps.lower
      have cmp := ps.same l
      have co := w.fail q.p q.q q.ne q.dir q.quiet fail (by omega)
      have rem := w.rest
      rw [h,Data.first]
      refine ⟨(w.discard fail).mono (by omega),?_⟩
      have : u.W e+u.g < u.a+u.b := by omega
      unfold Data.W Data.first at *;omega
    | move l y h _ t one fail _ _ =>
      have lo := (w.position q.q y).lower
      have co := w.fail q.p q.q q.ne q.dir q.quiet fail (by omega)
      have rem := w.rest
      have := q.q
      unfold Data.ok at *
      rw [h,Data.first]
      refine ⟨(w.discard fail).mono (by omega),?_⟩
      have : u.W e+u.g < u.a+u.b := by omega
      unfold Data.W Data.first at *;omega
  have res := reserveStep w.toLayout q.p q.q q.ne q.dir q.quiet w.reserve sf D (by omega) (.inl (by omega))
  exact ⟨v,q,z.act,H,A,by omega,D,⟨f,fun m hm => w.bound _ (by omega),res,paid.1,
    fun i j l hi t big => w.safe _ _ _ hi t (by omega), by omega,
    by have := paid.2;omega,.inl paid.2⟩,paid.2⟩

theorem Step.free (s : Step x e u v a b n) (w : Level x e u)
    (h : v.S=u.S) (t : a=u.b) : Paid x v.S (v.H+2) := by
  have := w.init
  have := w.ord
  have := w.rest
  have := s.H
  unfold Data.ok at *
  rw [h]; exact w.past.mono (by omega)

theorem Level.fullCost (w : Level x e u) (pa : Paid x u.S (u.H+2))
    (o : Oriented x u a b) (extra : Quiet x u b k) :
    3*(u.W e+k) < 2*max u.b (u.H+k) := by
  have := w.total
  have t := w.room
  unfold Data.W at t
  apply w.charge (i:=0) (by omega) (by omega) (pa.mono (by omega)) (by omega)
  have := paidExtra w.toLayout o.p o.q o.ne o.dir extra (max u.b (u.H+k)+2)
  omega
end Five
end
end
