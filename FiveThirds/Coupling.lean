module

public import FiveThirds.Branches

@[expose] public section

/-! ## Cross -/

section
open scoped Classical
noncomputable section
namespace Five
set_option maxHeartbeats 2400000
set_option linter.unusedSectionVars false
variable {α : Type} [Fintype α] {x : Nat → α} {u v : Data} {i j n a b m t k l r s e z g : Nat}

def Cross (x : Nat → α) (u : Data) (a b i : Nat) :=
  u.Gap x i b ∧ u.Gap x (i+b) a

def pre (a r : Nat) := if r=a then a+a else a
def post (b t : Nat) := if t=b then b else 0
def span (a b r t : Nat) := pre a r + post b t
def dist (a b r t : Nat) := b + span a b r t

structure Body (x : Nat → α) (u : Data) (a b r t i : Nat) : Prop where
  head : u.Gap x i a
  second : u.Gap x (i+a) r
  mid : u.Gap x (i+pre a r) b
  tail : u.Gap x (i+pre a r+b) t
  last : Cross x u a b (i+span a b r t)

def Segment (x : Nat → α) (u : Data) (a b r t i : Nat) :=
  u.Gap x i b ∧ Body x u a b r t (i+b)

theorem Cross.same (v : Cross x u a b i) (w : Cross x u a b j) :
    Same x i j (b+a+u.H) := by
  rw [Nat.add_assoc]
  exact ((Same.symm v.1).trans w.1 |>.take (m:=b) (by omega)).join ((Same.symm v.2).trans w.2)

theorem Cross.transfer (v : Cross x u a b i) (h : Same x i j (b+a+u.H)) :
    Cross x u a b j :=
  ⟨Same.trans v.1 (h.take (by omega)),Same.trans v.2 (h.skip b (by omega))⟩

theorem Body.same (v : Body x u a b r t i) (w : Body x u a b r t j) :
    Same x i j (span a b r t+(b+a+u.H)) := by
  have s : Same x i j (pre a r) := by
    have e := Same.take ((Same.symm v.head).trans w.head) (m:=a) (by omega)
    unfold pre
    split
    · subst r;exact e.join (Same.take ((Same.symm v.second).trans w.second) (by omega))
    exact e
  have z : Same x (i+pre a r) (j+pre a r) (post b t) := by
    apply Same.take ((Same.symm v.mid).trans w.mid)
    unfold post;split <;> omega
  apply (s.join z).join
  exact v.last.same w.last

theorem Segment.start (v : Segment x u a b r t i) : Cross x u a b i := ⟨v.1,v.2.head⟩

theorem Segment.same (v : Segment x u a b r t i) (w : Segment x u a b r t j) :
    Same x i j (dist a b r t+(b+a+u.H)) := by
  unfold dist;rw [Nat.add_assoc b]
  exact (Same.take ((Same.symm v.1).trans w.1) (m:=b) (by omega)).join (v.2.same w.2)

theorem Segment.back (v : Segment x u a b r t i) (f : Layout x u) (o : Oriented x u a b)
    (_ht : u.ok t) :
    x (i+dist a b r t-1)=u.last x (if t=b then b else a) := by
  unfold dist span post
  split
  · rw [← Nat.add_assoc i,← Nat.add_assoc (i+b)]
    exact (f.before o.q v.2.mid).symm
  rw [Nat.add_zero,← Nat.add_assoc i]
  unfold pre;split
  · subst r; rw [← Nat.add_assoc];exact (f.before o.p v.2.second).symm
  exact (f.before o.p v.2.head).symm

theorem Layout.separate (f : Layout x u) (hs : u.ok s) (g : u.Gap x i s)
    (h : u.Mark x j) (l : i<j) : i+s≤j := by
  by_contra bad
  have z := ((f.loop _ hs).transfer g).gap (j-i) (by omega) (by omega)
  rw [Nat.add_sub_cancel' (by omega)] at z
  exact z ((Same.symm (f.mark hs g)).trans h)

theorem Segment.loop (v : Segment x u a b r t i) (f : Layout x u) (o : Oriented x u a b) :
    Loop x (b+a+u.H) i (dist a b r t) := by
  have pb := f.positive o.q
  have pa := f.positive o.p
  refine ⟨by unfold dist;omega,?_,?_⟩
  · unfold dist; rw [← Nat.add_assoc i]; exact v.start.same v.2.last
  intro k p l same
  have w := v.start.transfer same
  have mk := f.mark o.q w.1
  have m := f.separate o.q v.1 mk (by omega)
  have ad (z : Nat) (g : u.Gap x z a) (le : z≤i+k) : z+a≤i+k := by
    by_cases eq : z=i+k
    · rw [eq] at g; exact (o.ne (f.gapUnique o.p o.q g w.1)).elim
    exact f.separate o.p g mk (by omega)
  have sa := ad _ v.2.head m
  have h : i+b+pre a r≤i+k := by
    unfold pre;split
    · subst r;have := ad _ v.2.second sa; omega
    exact sa
  unfold dist span post at l
  split at l
  · subst t
    have eq : i+b+pre a r=i+k := by
      by_contra bad
      have := f.separate o.q v.2.mid mk (by omega)
      omega
    have last := v.2.tail
    rw [eq] at last
    exact o.ne (f.gapUnique o.p o.q w.2 last)
  omega
end Five
end
end

/-! ## Decode -/

section
open scoped Classical
noncomputable section
namespace Five
set_option maxHeartbeats 2400000
set_option linter.unusedSectionVars false
variable {α : Type} [Fintype α] {x : Nat → α} {u v : Data} {i j n a b m t k l r s e z g : Nat}

namespace Double
variable (d : Double x e u a b n)
include d

theorem nextB (hi : u.first≤i) (prev : x (i-1)=u.last x a) (p : u.Gap x i a) :
    u.Gap x (i+a) b := by
  obtain ⟨s,hs,z⟩ := d.w.cover _ (by omega) (d.w.finish d.p p)
  rcases d.either hs with h|h <;> subst s
  · exact (d.noAAA ⟨i,hi,prev,p,z⟩).elim
  exact z

theorem nextA (hi : u.first≤i) (prev : x (i-1)=u.last x b) (p : u.Gap x i b) :
    u.Gap x (i+b) a := by
  obtain ⟨s,hs,z⟩ := d.w.cover _ (by omega) (d.w.finish d.q p)
  rcases d.either hs with h|h <;> subst s
  · exact z
  exact (d.noBBB ⟨i,hi,prev,p,z⟩).elim

theorem decode (hr : u.ok r) (ht : u.ok t) (p : Pick x u a b r t) (hi : u.first≤i)
    (prev : x (i-1)=u.last x b) (h : u.Gap x i a) (g : u.Gap x (i+a) r) :
    Body x u a b r t i := by
  have ne := d.ne
  have pa := d.w.positive d.p
  have core : u.Gap x (i+pre a r) b ∧ ∃ z, u.first≤z ∧ x (z-1)=u.last x r ∧
      u.Gap x z a ∧ z+a=i+pre a r := by
    rcases d.either hr with he|he <;> subst r
    · simp only [pre,ite_true,← Nat.add_assoc i]
      have w := (d.w.before d.p h).symm
      exact ⟨d.nextB (by omega) w g,i+a,by omega,w,g,rfl⟩
    simp only [pre,ite_eq_right ne.symm]
    exact ⟨g,i,hi,prev,h,rfl⟩
  obtain ⟨q,z,l,y,f,eq⟩ := core
  obtain ⟨s,hs,w⟩ := d.w.cover _ (by omega) (d.w.finish d.q q)
  obtain ⟨j,hj,pj,aj,bj,gj⟩ := p
  have st : s=t := d.fixed l hj hr y pj f aj (by rwa [eq]) bj hs ht (by rwa [eq]) gj
  subst s
  refine ⟨h,g,q,w,?_⟩
  unfold span post
  rcases d.either ht with he|he <;> subst t
  · rw [ite_eq_right ne,Nat.add_zero];exact ⟨q,w⟩
  rw [ite_eq_left rfl,← Nat.add_assoc i]
  exact ⟨w,d.nextA (by omega) (d.w.before d.q q).symm w⟩

theorem sample (hr : u.ok r) (ht : u.ok t) (p : Pick x u a b r t) :
    ∃ i, Segment x u a b r t i ∧
      Alive x (dist a b r t+(b+a+u.H)) (block x (dist a b r t+(b+a+u.H)) i) := by
  have triple : Triple x u b a r := by
    rcases d.either hr with h|h <;> subst r
    · exact d.bAA
    obtain ⟨_,_,_,_,_,_,q⟩ := d.pairing
    exact q.triple
  obtain ⟨i,hi,y,f,g⟩ := triple
  obtain ⟨N,hN⟩ := late x (dist a b r t+(b+a+u.H))
  obtain ⟨z,hz,eq⟩ := d.test hi (show a≤a+b by omega) (N+b+u.first)
  have h := block_eq.mp eq.symm
  have pos : 0<i := by have := d.w.rest; unfold Data.first at hi;omega
  have pre := (h 0 (by omega)).symm.trans y
  have m := h.skip 1 (m:=u.H+a+1) (by omega)
  rw [Nat.sub_add_cancel pos] at m
  have v := Same.trans f (m.take (m:=a+u.H) (by omega))
  have w := d.w.readGap (by omega) hr g (m.skip a (by omega))
  have vv : u.Gap x (z+1) a := v
  obtain ⟨_,q⟩ := d.w.visiblePrevious d.q (by omega) (d.w.mark d.p vv) (by simpa using pre)
  refine ⟨z+1-b,⟨q,?_⟩,hN _ (by omega)⟩
  rw [Nat.sub_add_cancel (by omega)]
  exact d.decode hr ht p (by omega) (by simpa using pre) vv w

theorem startPair :
    (u.l=b ∧ u.Gap x u.first a) ∨ (u.l=a ∧ Cross x u a b u.first) := by
  obtain ⟨s,hs,g,ps⟩ := d.w.firstPos
  have sw := d.smallW
  have ord := d.w.ord
  have pos := d.w.rest
  have sum := d.sum
  have lo := d.lower
  have ini := d.w.init
  have ne : u.l≠s := by
    intro e
    have := ps.same e
    unfold Data.ok at *;omega
  rcases d.either ini with e|e
  · have eq := (d.either hs).resolve_left (by omega)
    subst s
    obtain ⟨r,hr,y⟩ := d.w.cover _ (by omega) (d.w.finish d.q g)
    rcases d.either hr with h|h <;> subst r
    · exact .inr ⟨e,g,y⟩
    have p := d.w.positive d.q
    have eq := d.w.safe _ _ _ (show u.first<u.first+b by omega) ((Same.symm g).trans y) (.inr (by omega))
    have := d.w.total
    have := d.p
    have := d.q
    unfold Data.ok Data.first Data.W at *
    omega
  have eq := (d.either hs).resolve_right (by omega)
  subst s
  exact .inl ⟨e,g⟩
end Double
end Five
end
end

/-! ## Duo -/

section
open scoped Classical
noncomputable section
namespace Five
set_option maxHeartbeats 2400000
set_option linter.unusedSectionVars false
variable {α : Type} [Fintype α] {x : Nat → α} {u v : Data} {i j n a b m t k l r s e z g : Nat}

structure Template (x : Nat → α) (u : Data) (a b r t i : Nat) : Prop where
  left : u.ok r
  right : u.ok t
  pick : Pick x u a b r t
  seg : Segment x u a b r t i
  live : Alive x (dist a b r t+(b+a+u.H)) (block x (dist a b r t+(b+a+u.H)) i)

structure Duo (x : Nat → α) (u : Data) (a b r t s l i j : Nat) : Prop where
  one : Template x u a b r t i
  two : Template x u a b s l j
  rs : r≠s
  tl : t≠l
  ord : dist a b r t < dist a b s l

theorem win (o : Oriented x u a b) (hr : u.ok r) (ht : u.ok t) (hs : u.ok s) (hl : u.ok l)
    (rs : r≠s) (tl : t≠l) (pa : 0<a) (pb : 0<b) :
    dist a b r t ≠ dist a b s l ∧ dist a b r t + dist a b s l = 3*(a+b) ∧
    a+b≤dist a b r t ∧ dist a b s l≤2*(a+b) := by
  have := o.either hr
  have := o.either ht
  have := o.either hs
  have := o.either hl
  have := o.ne
  unfold dist span pre post
  split_ifs <;> omega

theorem Double.duo (d : Double x e u a b n) : ∃ r t s l i j, Duo x u a b r t s l i j := by
  obtain ⟨t,l,ht,hl,ne,p,q⟩ := d.pairing
  obtain ⟨i,h,g⟩ := d.sample d.p ht p
  obtain ⟨j,y,z⟩ := d.sample d.q hl q
  have u1 : Template x u a b a t i := ⟨d.p,ht,p,h,g⟩
  have u2 : Template x u a b b l j := ⟨d.q,hl,q,y,z⟩
  have := (win d.toOriented d.p ht d.q hl d.ne ne (d.w.positive d.p) (d.w.positive d.q)).1
  by_cases v : dist a b a t < dist a b b l
  · exact ⟨_,_,_,_,_,_,u1,u2,d.ne,ne,v⟩
  exact ⟨_,_,_,_,_,_,u2,u1,d.ne.symm,ne.symm,by omega⟩

def Entry (x : Nat → α) (u : Data) (a b r t i : Nat) :=
  ∃ g, u.g≤g ∧ g≤dist a b r t ∧
    Same x (i+(dist a b r t-g)) u.S (g+(b+a+u.H))

theorem Template.enterB (p : Template x u a b r t i) (d : Double x e u a b n)
    (lb : u.l=b) (h : u.Gap x u.first a) (g : u.Gap x (u.first+a) r) :
    Entry x u a b r t i := by
  have ps := d.w.rest
  have prev := d.w.preLetter
  have st := d.w.start
  rw [lb] at prev st
  have bod := d.decode p.left p.right p.pick (Nat.le_refl _) prev h g
  refine ⟨u.g+span a b r t,by omega,by unfold dist;omega,?_⟩
  rw [show dist a b r t-(u.g+span a b r t)=b-u.g by unfold dist;omega,Nat.add_assoc u.g]
  apply ((Same.skip (Same.symm p.seg.1) (b-u.g) (m:=u.g) (by omega)).trans (st.take (by omega))).join
  rw [show i+(b-u.g)+u.g=i+b by omega]
  exact p.seg.2.same bod

theorem Template.enterA (p : Template x u a b r t i) (d : Double x e u a b n)
    (la : u.l=a) (h : Cross x u a b u.first) (ta : t=a) :
    Entry x u a b r t i := by
  have ps := d.w.rest
  have st := d.w.start
  rw [la] at st
  have endA : u.Gap x (i+(dist a b r t-a)) a := by
    unfold dist span post
    rw [ite_eq_right (show t≠b by have := d.ne; omega),Nat.add_zero]
    unfold pre;split
    · subst r
      rw [show i+(b+(a+a)-a)=i+b+a by omega];exact p.seg.2.second
    rw [show i+(b+a-a)=i+b by omega];exact p.seg.2.head
  have big : a≤dist a b r t := by unfold dist span pre;split <;> omega
  refine ⟨u.g,by omega,by omega,?_⟩
  rw [show i+(dist a b r t-u.g)=i+(dist a b r t-a)+(a-u.g) by omega]
  apply ((Same.skip (Same.symm endA) (a-u.g) (m:=u.g) (by omega)).trans (st.take (by omega))).join
  rw [show i+(dist a b r t-a)+(a-u.g)+u.g=i+b+span a b r t by unfold dist at *;omega]
  exact p.seg.2.last.same h

theorem Duo.entry (p : Duo x u a b r t s l i j) (d : Double x e u a b n) :
    Entry x u a b r t i ∨ Entry x u a b s l j := by
  rcases d.startPair with ⟨lb,h⟩|⟨la,h⟩
  · obtain ⟨w,hw,g⟩ := d.w.cover _ (by omega) (d.w.finish d.p h)
    have := p.one.left
    have := p.two.left
    have := p.rs
    unfold Data.ok at *
    by_cases z : w=r
    · subst w; exact .inl (p.one.enterB d lb h g)
    have : w=s := by omega
    subst w; exact .inr (p.two.enterB d lb h g)
  have := d.either p.one.right
  have := d.either p.two.right
  have := p.tl
  by_cases z : t=a
  · exact .inl (p.one.enterA d la h z)
  exact .inr (p.two.enterA d la h (by omega))
end Five
end
end

/-! ## Auxiliary -/

section
open scoped Classical
noncomputable section
namespace Five
set_option maxHeartbeats 2400000
set_option linter.unusedSectionVars false
variable {α : Type} [Fintype α] {x : Nat → α} {u v : Data} {i j n a b m t k l r s e z g : Nat}

def combine (u : Data) (a b r t s l i j m g : Nat) : Data :=
  ⟨b+a+u.H,dist a b r t,dist a b s l,fun k => if k=dist a b r t then i else j,u.S,m,g⟩

theorem Duo.construct (p : Duo x u a b r t s l i j) (d : Double x e u a b n) :
    ∃ v, Layout x v ∧ SuffixStep x u v a ∧ v.H=b+a+u.H ∧ v.S=u.S ∧
    a+b≤v.a ∧ v.b≤2*(a+b) ∧ v.a+v.b=3*(a+b) := by
  have f := d.w.toLayout
  have o := d.toOriented
  have pa := f.positive o.p
  have pb := f.positive o.q
  have ord := p.ord
  obtain ⟨_,sum,sa,sb⟩ := win o p.one.left p.one.right p.two.left p.two.right p.rs p.tl pa pb
  have small : dist a b r t≤b+a+u.H := by have := d.low; have := d.sum;have := f.total;omega
  obtain ⟨m,g,rem,init,entry⟩ : ∃ m g, (0<g ∧ g≤m ∧ u.g≤g) ∧
      (m=dist a b r t ∨ m=dist a b s l) ∧
      Same x ((if m=dist a b r t then i else j)+(m-g)) u.S (g+(b+a+u.H)) := by
    have := f.rest
    rcases p.entry d with ⟨g,h,w,z⟩|⟨g,h,w,z⟩
    · exact ⟨_,g,⟨by omega,w,h⟩,.inl rfl,by simpa using z⟩
    exact ⟨_,g,⟨by omega,w,h⟩,.inr rfl,by rwa [ite_eq_right (by omega)]⟩
  let v := combine u a b r t s l i j m g
  have A : v.a=dist a b r t := rfl
  have B : v.b=dist a b s l := rfl
  have H : v.H=b+a+u.H := rfl
  have ci : v.c v.a=i := by simp [v,combine]
  have cj : v.c v.b=j := by simp [v,combine,show dist a b s l≠dist a b r t by omega]
  have next : u.first≤v.first := by change u.S+u.g≤u.S+g;omega
  have first := p.one.seg
  have sec := p.two.seg
  have suff : SuffixStep x u v a := by
    refine ⟨by omega,?_,?_⟩
    · rw [ci,show i+(v.H-u.H)=i+b+a by omega]; exact f.finish o.p first.2.head
    rw [ci,show i+(v.H-u.H-1)=i+b+a-1 by omega]; exact (f.before o.p first.2.head).symm
  refine ⟨v,⟨by omega,by omega,by omega,?_,?_,?_,?_,?_,init,⟨rem.1,rem.2.1⟩,entry,?_⟩,
    suff,H,rfl,sa,sb,sum⟩
  · unfold Data.last
    rw [ci,cj,A,B,show i+(dist a b r t-1)=i+dist a b r t-1 by omega,
      show j+(dist a b s l-1)=j+dist a b s l-1 by omega,
      first.back f o p.one.right, sec.back f o p.two.right]
    have e1 : (if t=b then b else a)=t := by have := o.either p.one.right;split <;> omega
    have e2 : (if l=b then b else a)=l := by have := o.either p.two.right;split <;> omega
    rw [e1,e2]
    exact fun h => p.tl (f.prevType p.one.right p.two.right h)
  · unfold Data.after
    rw [ci,cj,H,show i+(b+a+u.H)=i+b+a+u.H by omega,show j+(b+a+u.H)=j+b+a+u.H by omega]
    intro h
    exact p.rs (f.gapType p.one.left p.two.left ((f.read p.one.left first.2.second).trans
      (h.trans (f.read p.two.left sec.2.second).symm)))
  · intro y hy
    unfold Data.Mark
    rcases hy with q|q
    · rw [q];exact Same.refl _ _ _
    rw [q,ci,cj,H];exact first.start.same sec.start
  · intro y hy
    rcases hy with q|q
    · rw [q,ci,A,H];exact first.loop f o
    rw [q,cj,B,H];exact sec.loop f o
  · intro y hy
    rcases hy with q|q
    · rw [q,ci,A,H];exact p.one.live
    rw [q,cj,B,H];exact p.two.live
  intro z hz mk
  unfold Data.Mark at mk
  rw [ci,H] at mk
  have w := first.start.transfer mk
  obtain ⟨y,hy,h⟩ := f.cover _ (by omega) (f.finish o.p w.2)
  have prev := (f.before o.q w.1).symm
  have alt : y=r ∨ y=s := by
    have := p.one.left
    have := p.two.left
    have := p.rs
    unfold Data.ok at *;omega
  rcases alt with q|q <;> subst y
  · refine ⟨v.a,.inl rfl,?_⟩
    unfold Data.Gap;rw [ci,A,H]
    exact first.same (j:=z) ⟨w.1,d.decode hy p.one.right p.one.pick (by omega) prev w.2 h⟩
  refine ⟨v.b,.inr rfl,?_⟩
  unfold Data.Gap;rw [cj,B,H]
  exact sec.same (j:=z) ⟨w.1,d.decode hy p.two.right p.two.pick (by omega) prev w.2 h⟩
end Five
end
end

/-! ## Single -/

section
open scoped Classical
noncomputable section
namespace Five
set_option maxHeartbeats 2400000
set_option linter.unusedSectionVars false
variable {α : Type} [Fintype α] {x : Nat → α} {u v : Data} {i j n a b m t k l r s e z g : Nat}

/-- A level formed by coupling the two possible run lengths cannot
itself have two different recurring positive run lengths. Even the
single remaining possibility costs too much. -/
theorem auxiliaryFalse (del : Delayed x) (v0 : Level x e v) (pa : Paid x v.S (v.H+2))
    (A : k≤v.a) (_B : v.b≤2*k) (total : v.a+v.b=3*k) (H : v.H≤2*k)
    (low : 5*k<4*v.W e) (high : 3*v.W e<4*k) : False := by
  obtain ⟨a,b,o⟩ := orient v0.toLayout del
  obtain ⟨n,q⟩ := maximal v0 o
  have sm := q.sum
  have reg : Regular x v a b n := by
    by_contra bad
    have := (doubleOf v0 q bad).low
    omega
  have z : n=0 := by
    by_contra bad
    have := v0.fullCost pa o q.quiet
    have := Nat.le_mul_of_pos_left b (show 0<n by omega)
    have := o.q
    have := v0.ord
    unfold Data.ok at *
    omega
  subst n
  obtain ⟨w,s⟩ := upgrade v0 q reg
  obtain ⟨_,_,_,ps⟩ := s.lev.firstPos
  have h := ps.lower
  have dd := s.D
  have bb := s.B
  have pb := v0.positive q.q
  have fail (f : Failed x v v.g 0) :=
    v0.fail q.p q.q q.ne q.dir q.quiet f (by simp)
  rw [Nat.zero_mul] at bb dd
  have y : w.S=v.S ∨ (w.S=v.first ∧ Failed x v v.g 0) := by
    cases s.act with
    | pp _ _ hs _ _ | pq _ _ hs _ _ _ | qp _ _ hs _ _ | qq _ _ hs _ _ _ => exact .inl hs
    | jump _ _ hs _ _ _ f => exact .inr ⟨hs,f⟩
    | move _ _ _ _ _ no _ _ _ => rw [Nat.zero_mul] at no; omega
  rcases y with eq|⟨eq,f⟩
  · unfold Data.W at *;omega
  have := fail f
  rw [Nat.zero_mul] at this
  unfold Data.W Data.first at *; omega

theorem regular (del : Delayed x) (w : Level x e u) (q : Maximal x u a b n) :
    Regular x u a b n := by
  by_contra bad
  have d := doubleOf w q bad
  obtain ⟨_,_,_,_,_,_,p⟩ := d.duo
  obtain ⟨v,f,sf,h,s,sm,big,sum⟩ := p.construct d
  have t := f.total
  have eq := d.sum
  have t' := w.total
  have l := d.low
  have r := d.lower
  have ord := w.ord
  have ord' := f.ord
  have D : v.D=u.D+(a+b) := by omega
  have rs := reserveStep w.toLayout q.p q.q q.ne q.dir d.many w.reserve sf D (by omega) (.inr (by omega))
  have cost : Paid x v.S (v.H+2) := by
    rw [s]
    have := w.rest
    have := w.init
    unfold Data.ok at *
    exact w.past.mono (by omega)
  have enough := w.enough
  have W : v.W e=u.W e+(a+b) := by unfold Data.W;omega
  have w1 : v.W e<v.b := by omega
  have v0 : Level x e v :=
    ⟨f,fun i hi => w.bound _ (by omega),rs,cost.mono (by omega),
      fun _ _ _ lt cmp lim => w.safe _ _ _ lt cmp (by omega),by omega,by omega,.inl w1⟩
  exact auxiliaryFalse del v0 cost sm big sum (by omega) (by omega) (by omega)

theorem Level.step (w : Level x e u) (del : Delayed x) :
    ∃ v a b n, Step x e u v a b n := by
  obtain ⟨a,b,o⟩ := orient w.toLayout del
  obtain ⟨n,q⟩ := maximal w o
  obtain ⟨v,s⟩ := upgrade w q (regular del w q)
  exact ⟨v,a,b,n,s⟩
end Five
end
end
