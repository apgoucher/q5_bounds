import Q5Bounds.Q5.Lower.Frontend.CodeHeadShortInject

/-! # Pair projections below the bound for first-order reads

Opening the two existential witnesses costs less than 2^241. Keep this
smaller bound through the two doubleton splits and discharge the
resulting coordinate equalities by cuts in the final common context. -/
set_option pp.maxSteps 2500
noncomputable section
namespace Q5Bounds.Frontend.SetProof.HeadForcing
open Q5Bounds.Q5.Lower
open LaverWA0 VonNeumannArithmetic
open CodeInduction CodeInduction.ForcedFinish
open SetArithmetic (rename two three)
open GraphKit (depth)
open Force (Pf K Site get pad ap carry comp checkAt edge carryEdge carryValid)
open Atoms.EqLogic (eqAt memAt carryEq carryActive)
open Foundation (carryMem)
open GraphCollect.Assemble.Gap.Early.Index.DC.First
open Q5Bounds.Theory (ordinalFormula)
open Q5Bounds.Choice (seqFormula)
open Decide (carryCheck)
open Decide.Graph (carryPair)
open Search.Reflection.Operation.Forward.Joint.Lookup.Listing.BoundedName (Table)
open private lower from Q5Bounds.Q5.Lower.Frontend.CodeSiteRankDown
namespace Dependent.Transition
variable {n m d h e : Nat} {Γ : List (HF.Formula n)} {Δ : List (HF.Formula m)}
  {w : Site n} {f : Fin n → Fin m}
  {p q z s i κ I X Y R B V H L U J T t b y a : Fin n}

namespace Short
namespace Inject
open Normal
open Decide (carryNotEq carryNotMem denyEq denyMem)
variable {v u r x c l : Fin n}
attribute [local irreducible] Q5Bounds.Choice.SetForcing.Atomic.translate

open private Normal.Double.carryBelow from Q5Bounds.Q5.Lower.Frontend.CodeHeadBoundsDouble
namespace Low
private def dataF : HF.Formula 5 :=
  andF (doubleton 2 2 1) (andF (doubleton 2 3 0) (doubleton 1 0 4))

private theorem extract (O : Force.Preorder Γ w) (vp : Pf Γ (Force.valid w p) 512)
    (pair : Pf Γ (pairAt w p u v z) (2^239+218))
    (go : ∀ {m} {Δ : List (HF.Formula m)} {f : Fin n → Fin m}, Force.extend f Γ Δ →
      ∀ q i x, Pf Δ (Force.valid (w.map f) q) 512 → Pf Δ (edge (w.map f) q (f p)) (2^239+32) →
      Pf Δ (doubleAt (w.map f) q (f u) (f u) i) (2^245) →
      Pf Δ (doubleAt (w.map f) q (f u) (f v) x) (2^245) →
      Pf Δ (doubleAt (w.map f) q i x (f z)) (2^245) → Pf Δ .bot e) :
    Pf Γ .bot (max (2^240) e+88) := by
  change Pf Γ (tr p w.carrier w.order (three u v z) (ex (ex dataF))) _ at pair
  refine pad (openEx (e:=max (2^240) e+69) O vp (by decide +kernel) pair ?_) (by omega)
  intro m Δ f k q i vq qp h
  have vq' := pad vq (by decide : 0 ≤ 512)
  refine pad (openEx (e:=max (2^240) e+50) (O.map k) vq' (by decide +kernel) h ?_) (by omega)
  intro l Θ g j r x vr rq h'
  have kj := comp k j
  have vr' := pad vr (by decide : 0 ≤ 512)
  have v₁ := carryValid j vq'
  have rp := chainJoin (O.map kj) (carryValid kj vp) v₁ vr' rq (carry j qp)
  unfold dataF at h'
  refine pad (openBoth (a:=doubleton (2:Fin 5) 2 1) (e:=max (2^240) e+25) (O.map kj) vr' (.every .arrow)
    (by decide +kernel) h' ?_) (by omega)
  intro b Λ h₁ a t vt tr' one rest
  have kja := comp kj a
  have vt' := pad vt (by decide : 0 ≤ 512)
  have v₂ := carryValid a vr'
  have tp := chainJoin (O.map kja) (carryValid kja vp) v₂ vt' tr' (carry a rp)
  refine pad (openBoth (a:=doubleton (2:Fin 5) 3 0) (e:=e) (O.map kja) vt' (.every .arrow)
    (by decide +kernel) rest ?_) (by omega)
  intro b' Ξ h₂ a' s vs st both outer
  have full := comp kja a'
  have vs' := pad vs (by decide : 0 ≤ 512)
  have v₃ := carryValid a' vt'
  have sp := chainJoin (O.map full) (carryValid full vp) v₃ vs' st (carry a' tp)
  erw [indexDouble (w:=w.map (h₁ ∘ g ∘ f))] at one
  erw [indexDouble (w:=w.map (h₂ ∘ h₁ ∘ g ∘ f))] at both outer
  have one' := Normal.Double.carryBelow a' (O.map kja) vt' vs' st one
  exact go full s (h₂ (h₁ (g i))) (h₂ (h₁ x)) vs' (pad sp (by decide))
    (pad one' (by decide)) (pad both (by decide)) (pad outer (by decide))

theorem unpack (O : Force.Preorder Γ w) (vp : Pf Γ (Force.valid w p) 512)
    (pair : Pf Γ (pairAt w p x y z) d)
    (go : ∀ {m} {Δ : List (HF.Formula m)} {f : Fin n → Fin m}, Force.extend f Γ Δ →
      ∀ q u v, Pf Δ (Force.valid (w.map f) q) 512 → Pf Δ (edge (w.map f) q (f p)) 512 →
      Pf Δ (doubleAt (w.map f) q (f x) (f x) u) (2^245) →
      Pf Δ (doubleAt (w.map f) q (f x) (f y) v) (2^245) →
      Pf Δ (doubleAt (w.map f) q u v (f z)) (2^245) → Pf Δ .bot e) :
    Pf Γ .bot (max d (max e (2^240))+120) := by
  have k := Force.addContext Γ (pairAt w p x y z)
  have step : Pf (pairAt w p x y z :: Γ) .bot (max e (2^240)+100) := by
    have v := carryValid k vp
    refine pad (extract (e:=max e (2^240)+8) (u:=x) (v:=y) (z:=z)
      (w:=w) (p:=p) (O.map k) v (get List.mem_cons_self) ?_) (by omega)
    intro m Δ f j q u t vq qp l r c
    let P := edge (w.map f) q (f p)
    have g : Force.extend f Γ (P :: Δ) := fun _ h => .tail _ (j _ (.tail _ h))
    have out := go g q u t (Order.extra P vq) (get List.mem_cons_self)
      (Order.extra P l) (Order.extra P r) (Order.extra P c)
    apply (qp.cut out).enlarge _ (by omega)
    exact of_decide_eq_true rfl
  apply (pair.cut step).enlarge _ (by omega)
  have sm := pairSize w p x y z
  simp only [price,depth,K]; omega

/-- The first coordinates have already been identified. One
second coordinate belongs to the other's doubleton, and conversely. -/
private theorem last (A : Foundation.Data Γ w) (O : Force.Preorder Γ w)
    (vp : Pf Γ (Force.valid w p) 512)
    (first : Pf Γ (eqAt w p x a) (2^245+20000))
    (hx : Pf Γ (doubleAt w p x y v) (2^245+20000))
    (ha : Pf Γ (doubleAt w p a b u) (2^245+20000))
    (hy : Pf Γ (memAt w p y u) (2^245+20000))
    (hb : Pf Γ (memAt w p b v) (2^245+20000)) :
    Pf Γ (eqAt w p y b) (2^245+30000) := by
  unfold eqAt
  refine pad (Decide.regular (d:=2^245+29000) (σ:=two y b) A vp (.eq 0 1) (by decide) ?_) (by decide)
  intro m Δ f i q vq qp no
  rw [SetArithmetic.two_map] at no
  have l := dropDouble i O vp vq qp ha
  have m' := lower (A.map i) (carryValid i vp) vq qp (carryMem i hy)
  refine pad (splitMember (e:=2^245+28000) (A.map i) (O.map i) vq l m' ?_) (by decide)
  intro j Ξ g k r vr rq split
  have ik := comp i k
  have neg := carryNotEq (w:=w.map f) (p:=q) (x:=f y) (y:=f b) k no
  rcases split with ya | yb
  · have op := O.map ik
    have B := A.map ik
    have hq := carryValid k vq
    have hp := carryValid ik vp
    have pq := carryEdge k qp
    have rp := chainJoin op hp hq vr rq pq
    have xa := B.lowerEq hp vr rp (carryEq ik first)
    have ax := flipEq B vr xa
    have yx := ap (ap (ap (B.here.trans _ _ _ _) vr) ya) ax
    have l' := dropDouble ik O vp vr rp hx
    have m'' := lower B hp vr rp (carryMem ik hb)
    refine pad (splitMember (e:=2^245+26000) B op vr l' m'' ?_) (by decide)
    intro j' Θ t s w' vw wr split'
    have C := B.map s
    have hq' := carryValid s hq
    have hr := carryValid s vr
    have rw' := carryEdge s rq
    have wq := chainJoin (op.map s) hq' hr vw wr rw'
    have no' := carryNotEq s neg
    rcases split' with bx | by'
    · have xy := C.lowerEq hr vw wr (carryEq s yx)
      have yes := ap (ap (ap (C.here.trans _ _ _ _) vw) xy) (C.symmetry vw bx)
      exact pad (denyEq vw wq no' yes) (by decide)
    · exact pad (denyEq vw wq no' (C.symmetry vw by')) (by decide)
  · exact pad (denyEq vr rq neg yb) (by decide)

structure Parts (Γ : List (HF.Formula n)) (w : Site n) (p x y z s t : Fin n) : Prop where
  one : Pf Γ (doubleAt w p x x s) (2^245+1000)
  both : Pf Γ (doubleAt w p x y t) (2^245+1000)
  outer : Pf Γ (doubleAt w p s t z) (2^245+1000)

theorem Parts.into (A : Foundation.Data Γ w) (O : Force.Preorder Γ w)
    (vp : Pf Γ (Force.valid w p) 512)
    (left : Parts Γ w p x y z s t) (right : Parts Γ w p a b z u v) :
    Pf Γ (memAt w p y v) (2^245+20000) := by
  have mem := hasMember A O vp left.outer (.inr rfl)
  have hit := hasMember A O vp left.both (.inr rfl)
  exact pad (covered (d:=2^245+1600) A O vp (pad right.outer (by decide))
    (pad right.one (by decide)) (pad right.both (by decide))
    (pad mem (by decide)) (pad hit (by decide))) (by decide)

/-- A common outer name gives both coordinate equalities. -/
theorem unique (A : Foundation.Data Γ w) (O : Force.Preorder Γ w)
    (vp : Pf Γ (Force.valid w p) 512)
    (left : Parts Γ w p x y z s t) (right : Parts Γ w p a b z u v) :
    Pf Γ (eqAt w p x a) (2^245+30000) ∧ Pf Γ (eqAt w p y b) (2^245+30000) := by
  have mem := hasMember A O vp right.outer (.inl rfl)
  have aa := hasMember A O vp left.one (.inl rfl)
  have ab := hasMember A O vp left.both (.inl rfl)
  have hit := common (d:=2^245+1600) A O vp (pad left.outer (by decide))
    (pad mem (by decide)) (pad aa (by decide)) (pad ab (by decide))
  have first := pad (singleton A O vp right.one hit) (show _ ≤ 2^245+20000 by decide)
  exact ⟨pad first (by decide),last A O vp first (pad left.both (by decide))
    (pad right.both (by decide)) (Parts.into A O vp left right) (Parts.into A O vp right left)⟩

end Low

theorem injectLow (A : Foundation.Data Γ w) (O : Force.Preorder Γ w)
    (vp : Pf Γ (Force.valid w p) 512)
    (left : Pf Γ (pairAt w p x y z) d) (right : Pf Γ (pairAt w p a b z) h)
    (go : ∀ {m} {Δ : List (HF.Formula m)} {f : Fin n → Fin m}, Force.extend f Γ Δ →
      ∀ q, Pf Δ (Force.valid (w.map f) q) 512 → Pf Δ (edge (w.map f) q (f p)) (2^238+6) →
      Pf Δ (eqAt (w.map f) q (f x) (f a)) (2^245) →
      Pf Δ (eqAt (w.map f) q (f y) (f b)) (2^245) → Pf Δ .bot e) :
    Pf Γ .bot (max (max d h) (max e (2^245+31000))+510) := by
  refine pad (Low.unpack (e:=max h (max e (2^245+31000))+380) O vp left ?_) (by omega)
  intro m Δ f j q s t vq qp one both outer
  have r' := carry j right
  rw [pairRename] at r'
  have down := pairBelow (O.map j) (carryValid j vp) vq (pad qp (by decide)) r'
  refine pad (Low.unpack (e:=max e (2^245+31000)+8) (O.map j) vq down ?_) (by omega)
  intro l Ξ g k r u v vr rq l' m' t'
  have jk := comp j k
  have op := O.map jk
  have q' := carryValid k vq
  have pq' := carryEdge k qp
  have rp := chainJoin op (carryValid jk vp) q' vr rq pq'
  have one' := dropDouble k (O.map j) vq vr rq one
  have both' := dropDouble k (O.map j) vq vr rq both
  have outer' := dropDouble k (O.map j) vq vr rq outer
  have h1 : Low.Parts Ξ (w.map (g ∘ f)) r (g (f x)) (g (f y)) (g (f z)) (g s) (g t) :=
    ⟨pad one' (by decide),pad both' (by decide),pad outer' (by decide)⟩
  have h2 : Low.Parts Ξ (w.map (g ∘ f)) r (g (f a)) (g (f b)) (g (f z)) u v :=
    ⟨pad l' (by decide),pad m' (by decide),pad t' (by decide)⟩
  obtain ⟨lq,rq'⟩ := Low.unique (A.map jk) op vr h1 h2
  let L := eqAt (w.map (g ∘ f)) r (g (f x)) (g (f a))
  let R := eqAt (w.map (g ∘ f)) r (g (f y)) (g (f b))
  have ext : Force.extend (g ∘ f) Γ (L :: R :: Ξ) := fun _ h => .tail _ (.tail _ (jk _ h))
  have done := go ext r (Order.extra L (Order.extra R vr))
    (Order.extra L (Order.extra R (pad rp (by decide))))
    (get List.mem_cons_self) (get (.tail _ List.mem_cons_self))
  apply (rq'.cut ((Order.extra R lq).cut done)).enlarge _ (by omega)
  have hl := Atoms.EqLogic.eqDepth (w.map (g ∘ f)) r (g (f x)) (g (f a))
  have hr := Atoms.EqLogic.eqDepth (w.map (g ∘ f)) r (g (f y)) (g (f b))
  simp only [price,depth,K]
  omega
end Inject
end Short
end Dependent.Transition
end Q5Bounds.Frontend.SetProof.HeadForcing
end

