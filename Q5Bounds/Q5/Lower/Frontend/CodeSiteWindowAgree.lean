import Q5Bounds.Q5.Lower.Frontend.CodeSiteWindowLabel

/-! # A common forced member makes the two winning indices equal

Disjointness identifies each competing set with the original family
member at p. The first hit from either row is therefore possible below
the other row at its original index, witnessed at p itself. -/
noncomputable section
namespace Q5Bounds.Frontend.SetProof.Search.Reflection.Operation.Forward.Joint.Lookup.Listing.Transversal
open Q5Bounds.Q5.Lower
open LaverWA0 VonNeumannArithmetic
open CodeInduction CodeInduction.ForcedFinish
open SetArithmetic (rename)
open GraphKit (depth depth_and depth_ex depth_rename)
open Order.Compose (Hit Goal done small)
open Force (Pf Site get ap pad carry comp edge carryEdge carryValid)
open Decide
open Prepared.Bearing.HeadSite (expanded)
open Measure.Pinned (targetSite)
open Atoms.EqLogic (memAt eqAt carryActive carryEq)
open Foundation (carryMem)
open Power.Recode
open private Line.rename_and Line.rename_ex Line.rename_comp
  from Q5Bounds.Q5.Lower.Frontend.CodeLineTheory
open private Union.single from Q5Bounds.Q5.Lower.Frontend.CodeSiteRankUnionFilterRead
open private Listing.lower Listing.basis from Q5Bounds.Q5.Lower.Frontend.CodeSiteRankDown
open Source.Forcing.Realize.Selector (hitF possibleF)
open Q5Bounds.Choice.SetForcing.Atomic (mapFive)
variable {n m d : Nat} {Γ : List (HF.Formula n)} {Δ : List (HF.Formula m)}
    {B U W M δ K σ c J S : Fin n} {f : Fin n → Fin m} {w : Site n}
    {p h u v r i j y z X Y Z x s : Fin n} {α : Fin 19 → Fin n} {Ω : List (HF.Formula 1)}
    {Q : HF.Formula n}

structure Winner (Γ : List (HF.Formula n)) (w : Site n) (B S σ y r i Y : Fin n) : Prop where
  valid : Pf Γ (Force.valid w r) 512
  point : Pf Γ (.mem y S) 512
  index : Pf Γ (.mem i σ) 48
  member : Pf Γ (.mem Y S) 512
  family : Pf Γ (memAt w r Y B) 512
  found : Pf Γ (memAt w r y Y) 512
  holds : Pf Γ (assigned w σ r i y) 512
  first : Pf Γ (firstAt w.carrier w.order σ S r Y i) 512

theorem Winner.map (h : Winner Γ w B S σ y r i Y) (e : Force.extend f Γ Δ) :
    Winner Δ (w.map f) (f B) (f S) (f σ) (f y) (f r) (f i) (f Y) := by
  have a := carry e h.holds
  have b := carry e h.first
  rw [assignedMap] at a
  rw [firstAtMap] at b
  exact ⟨carryValid e h.valid,carry e h.point,carry e h.index,carry e h.member,
    carryMem e h.family,carryMem e h.found,a,b⟩

theorem openWinner (h : Hit Γ (row (selectionSlots B S σ w.carrier w.order) y r) 8192)
    (sq : depth Q ≤ 430)
    (go : ∀ {m} {Δ : List (HF.Formula m)} {f : Fin n → Fin m}, Force.extend f Γ Δ →
      ∀ i Y, Winner Δ (w.map f) (f B) (f S) (f σ) (f y) (f r) i Y →
      Pf Δ (rename f Q) d) : Pf Γ Q (d+8400) := by
  let A := row (selectionSlots B S σ w.carrier w.order) y r
  have j := Force.addContext Γ A
  have u : Hit (A::Γ) (row (selectionSlots B S σ w.carrier w.order) y r) 0 :=
    ⟨get List.mem_cons_self,h.size⟩
  have t : Pf (A::Γ) Q (d+150) := by
    unfold row criteria at u
    rw [Line.rename_and,Line.rename_and,Line.rename_ex,Line.rename_ex] at u
    have vr : Pf (A::Γ) (Force.valid w r) 24 := u.left.pf
    have ys : Pf (A::Γ) (.mem y S) 48 := u.right.left.pf
    refine pad (Union.single (d:=d+48) u.right.right (Order.room sq) ?_) (by omega)
    intro Δ e t' s'
    refine pad (Union.single (d:=d) t' s' ?_) (by omega)
    intro Ξ k t _
    rw [Line.rename_comp]
    simp only [Line.rename_and,Line.rename_comp,mapFive,hitMap,possibleMap,rename] at t
    have i := comp e k
    have ext := comp (f:=id) (g:=Fin.succ ∘ Fin.succ) j i
    exact go (f:=(Fin.succ ∘ Fin.succ) ∘ id) ext 1 0
      ⟨pad (carryValid i vr) (by decide),pad (carry i ys) (by decide),
      pad t.left.pf (by decide),pad t.right.left.pf (by decide),pad t.right.right.left.pf (by decide),
      pad t.right.right.right.left.left.pf (by decide),pad t.right.right.right.left.right.pf (by decide),
      pad t.right.right.right.right.pf (by decide)⟩
  exact pad (t.inlineProof h.pf) (by omega)

private theorem notEarlier (D : Foundation.Data Γ w) (vp : Pf Γ (Force.valid w p) 512)
    (v : Winner Γ w B S σ z s j Z) (ps : Pf Γ (edge w p s) 4144)
    (ys : Pf Γ (.mem y S) 512) (mark : Pf Γ (assigned w σ p i y) (2^245+512))
    (yx : Pf Γ (memAt w p y x) (2^247)) (xz : Pf Γ (eqAt w p x Z) (2^248)) :
    Pf Γ (Force.N (.mem i j)) (2^248+2000) := by
  have yy := ap (D.here.refl p y) vp
  have yz := Decide.transport D vp yy xz yx
  have hit : Pf Γ (hitF w.carrier w.order σ p i y Z) (2^248+700) := by
    have t := (done yz).leftRight (done mark)
    have d : depth (memAt w p y Z) ≤ 86 := Atoms.Mem.memDepth w p y Z
    have a := assignedSize w σ p i y
    change Pf Γ (andF (memAt w p y Z) (assigned w σ p i y)) (2^248+700)
    exact pad (t (by rw [depth_and]; omega)) (by decide)
  have ok := possibleIntro (w:=w) (d:=2^248+700) (S:=S) (σ:=σ) (i:=i) (X:=Z)
    (pad vp (by decide)) (pad ps (by decide)) (pad ys (by decide)) hit
  have h := (Hit.mk v.first (small (firstAtSize ..))).atSlot i
  simp only [rename,possibleMap] at h
  let P := HF.Formula.mem i j
  have ij : Pf (P :: Γ) (.mem i j) 0 := get List.mem_cons_self
  have bad := ap (ap (Order.extra P h.pf) ij) (Order.extra P ok)
  exact pad ((done bad).imp (of_decide_eq_true rfl)) (by decide)

attribute [local irreducible] memAt eqAt Force.valid Force.edge Atoms.EqLogic.active

private theorem identifySet (a : Window Γ α B δ K σ c J S)
    (D : Foundation.Data Γ (targetSite α)) (un : Universe Γ α U W M)
    (vp : Pf Γ (Force.valid (targetSite α) p) 512)
    (sep : Separate Γ (targetSite α) (α 12) B p)
    (xb : Pf Γ (Atoms.EqLogic.active (targetSite α) p x B) 512)
    (zx : Pf Γ (memAt (targetSite α) p z x) (2^247))
    (ps : Pf Γ (edge (targetSite α) p s) 4144)
    (v : Winner Γ (targetSite α) B S σ z s j Z) :
    Pf Γ (eqAt (targetSite α) p x Z) (2^248) := by
  have l := Joint.Head.levelIn un.data.low a.family.small a.family.low
  have ib : Inside Γ (targetSite α) (α 12) B (2^125) :=
    ⟨pad (Greatest.Permutation.Diagonal.down un.data.low l a.family.inside) (by decide),
      pad a.family.live (by decide)⟩
  have ix := ib.child un.data xb
  exact sep (Force.sameContext Γ) x Z z ⟨pad ix.low (by decide),pad ix.live (by decide)⟩
    (a.ofLabel un v.member) (a.ofLabel un v.point)
    (pad (Decide.childMember D vp xb) (by decide))
    (pad (Listing.lower D v.valid vp ps v.family) (by decide))
    zx (pad (Listing.lower D v.valid vp ps v.found) (by decide))

private theorem sameLabel (E : Order.EqEnv Γ) (D : Foundation.Data Γ w)
    (agree : Common.Agreement Γ w σ) (vp : Pf Γ (Force.valid w p) 512)
    (jr : Pf Γ (.mem j σ) 48)
    (a : Pf Γ (assigned w σ p i y) (2^245+512))
    (b : Pf Γ (assigned w σ p j z) (2^245+512))
    (ij : Pf Γ (.eq i j) (2^248+2200)) :
    Pf Γ (eqAt w p z y) (2^248+8000) := by
  let P := assigned (w.map Fin.succ) σ.succ p.succ 0 y.succ
  let ρ : Fin (n+1) → Fin n := Fin.cases i id
  let τ : Fin (n+1) → Fin n := Fin.cases j id
  have sz : depth P ≤ 96 := assignedSize ..
  have k : ∀ t, Pf Γ (.eq (ρ t) (τ t)) (2^248+2200) :=
    Fin.cases ij fun t => pad (E.refl t) (by decide)
  have m := E.substitute P (sz.trans (by decide)) ρ τ k
  simp only [P,assignedMap] at m
  have m' : Pf Γ ((assigned w σ p i y).imp (assigned w σ p j y))
      (2^248+2200+69+12*depth P) := m
  have same : Pf Γ (.eq z y) (2^248+4200) := by
    let R := assigned w σ p j y
    have e := Force.addContext Γ R
    have q := agree e (i:=j) (r:=p) (j:=z) (k:=y)
      (Order.extra R vp) (Order.extra R jr) (Order.extra R b) (get List.mem_cons_self)
    have d := (done q).imp (by
      change depth (HF.Formula.imp (assigned w σ p j y) (.eq z y)) ≤ 430
      have := assignedSize w σ p j y
      simp only [depth]
      omega)
    exact pad (ap d (ap m' a)) (by omega)
  let T := eqAt (w.map Fin.succ) p.succ z.succ 0
  let μ : Fin (n+1) → Fin n := Fin.cases z id
  let ν : Fin (n+1) → Fin n := Fin.cases y id
  have st : depth T ≤ 86 := Atoms.EqLogic.eqDepth ..
  have h : ∀ t, Pf Γ (.eq (μ t) (ν t)) (2^248+4200) :=
    Fin.cases same fun t => pad (E.refl t) (by decide)
  have l := E.substitute T (st.trans (by decide)) μ ν h
  simp only [T,Atoms.EqLogic.renEq] at l
  have l' : Pf Γ ((eqAt w p z z).imp (eqAt w p z y))
      (2^248+4200+69+12*depth T) := l
  exact pad (ap l' (ap (D.here.refl p z) vp)) (by simp only [Force.T]; omega)

theorem Window.winners (a : Window Γ α B δ K σ c J S)
    (e : Force.extend α (expanded (target (site Ω))) Γ) (un : Universe Γ α U W M)
    (vp : Pf Γ (Force.valid (targetSite α) p) 512)
    (sep : Separate Γ (targetSite α) (α 12) B p)
    (xb : Pf Γ (Atoms.EqLogic.active (targetSite α) p x B) 512)
    (yx : Pf Γ (memAt (targetSite α) p y x) (2^247))
    (pr : Pf Γ (edge (targetSite α) p r) 4144)
    (l : Winner Γ (targetSite α) B S σ y r i Y)
    (zx : Pf Γ (memAt (targetSite α) p z x) (2^247))
    (ps : Pf Γ (edge (targetSite α) p s) 4144)
    (v : Winner Γ (targetSite α) B S σ z s j Z) :
    Pf Γ (eqAt (targetSite α) p z y) (2^248+8000) := by
  have D := Listing.basis e
  have o := Union.preorderAt e
  have aa := Common.downIndex o l.valid vp (pad pr (by decide)) l.holds
  have bb := Common.downIndex o v.valid vp (pad ps (by decide)) v.holds
  have xz := identifySet a D un vp sep xb zx ps v
  have xy := identifySet a D un vp sep xb yx pr l
  have ij := notEarlier D vp v ps l.point aa yx xz
  have ji := notEarlier D vp l pr v.point bb zx xy
  have ord := Order.Compose.ordOfReg (Order.Compose.regularAt a.coord)
  obtain ⟨region,_⟩ := Common.registered e a.stage.low un.data.high a.stage.order a.stage.below
  have trich := region.env.compare
    (pad (Order.Compose.ordinalDown ord l.index) (by decide))
    (pad (Order.Compose.ordinalDown ord v.index) (by decide))
  exact sameLabel a.stage.low.ground.equality D (a.agreement e un) vp v.index aa bb
    (pad (ap (ap trich ij) ji) (by decide))

private theorem underRows (a : Window Γ α B δ K σ c J S)
    (e : Force.extend α (expanded (target (site Ω))) Γ) (un : Universe Γ α U W M)
    (vp : Pf Γ (Force.valid (targetSite α) p) 512)
    (sep : Separate Γ (targetSite α) (α 12) B p)
    (xb : Pf Γ (Atoms.EqLogic.active (targetSite α) p x B) 512)
    (yx : Pf Γ (memAt (targetSite α) p y x) (2^247))
    (pr : Pf Γ (edge (targetSite α) p r) 4144)
    (l : Hit Γ (row (selectionSlots B S σ (α 14) (α 15)) y r) 8192)
    (zx : Pf Γ (memAt (targetSite α) p z x) (2^247))
    (ps : Pf Γ (edge (targetSite α) p s) 4144)
    (v : Hit Γ (row (selectionSlots B S σ (α 14) (α 15)) z s) 8192) :
    Pf Γ (eqAt (targetSite α) p z y) (2^248+26000) := by
  refine pad (openWinner (w:=targetSite α) (Q:=eqAt (targetSite α) p z y)
    (d:=2^248+16400) l (small (Atoms.EqLogic.eqDepth ..)) ?_) (by decide)
  intro m Δ f h i Y L
  rw [Atoms.EqLogic.renEq]
  have t := v.map h
  rw [rowMap,selectionMap] at t
  refine openWinner (w:=targetSite (f ∘ α)) (d:=2^248+8000)
    (Q:=eqAt (targetSite (f ∘ α)) (f p) (f z) (f y)) t
    (small (Atoms.EqLogic.eqDepth ..)) ?_
  intro k Ξ g h' j Z R
  rw [Atoms.EqLogic.renEq]
  have ext := comp h h'
  exact (a.map ext).winners (comp e ext) (un.map ext) (carryValid ext vp)
    (sep.map ext) (carryActive ext xb) (carryMem ext yx) (carryEdge ext pr)
    (L.map h') (carryMem ext zx) (carryEdge ext ps) R

theorem Window.agree (a : Window Γ α B δ K σ c J S)
    (e : Force.extend α (expanded (target (site Ω))) Γ) (un : Universe Γ α U W M)
    (p x y z r s : Fin n)
    (vp : Pf Γ (Force.valid (targetSite α) p) 512)
    (sep : Separate Γ (targetSite α) (α 12) B p)
    (xb : Pf Γ (Atoms.EqLogic.active (targetSite α) p x B) (2^247))
    (yx : Pf Γ (memAt (targetSite α) p y x) (2^247))
    (pr : Pf Γ (edge (targetSite α) p r) 4144)
    (l : Hit Γ (row (selectionSlots B S σ (α 14) (α 15)) y r) 8192)
    (zx : Pf Γ (memAt (targetSite α) p z x) (2^247))
    (ps : Pf Γ (edge (targetSite α) p s) 4144)
    (v : Hit Γ (row (selectionSlots B S σ (α 14) (α 15)) z s) 8192) :
    Pf Γ (eqAt (targetSite α) p z y) agreementHeight := by
  let X := Atoms.EqLogic.active (targetSite α) p x B
  have i := Force.addContext Γ X
  have t := underRows (x:=x) (p:=p) (z:=z) (y:=y) (r:=r) (s:=s)
    (a.map i) (comp e i) (un.map i) (Order.extra X vp) (sep.map i)
    (get List.mem_cons_self) (Order.extra X yx) (Order.extra X pr) (l.under X)
    (Order.extra X zx) (Order.extra X ps) (v.under X)
  have g : Pf Γ (X.imp (eqAt (targetSite α) p z y)) (2^248+26002) :=
    (done t).imp (by
      change depth (X.imp (eqAt (targetSite α) p z y)) ≤ 430
      have h : depth X ≤ 86 := Atoms.EqLogic.activeDepth ..
      have k := Atoms.EqLogic.eqDepth (targetSite α) p z y
      rw [depth]
      omega)
  exact pad (ap g xb) (by decide)
end Q5Bounds.Frontend.SetProof.Search.Reflection.Operation.Forward.Joint.Lookup.Listing.Transversal
end
