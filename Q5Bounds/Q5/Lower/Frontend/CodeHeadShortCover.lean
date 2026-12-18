import Q5Bounds.Q5.Lower.Frontend.CodeHeadShortDouble

/-! # Intersection and union of the two components of a forced pair -/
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
open private Normal.Double.carryBelow from Q5Bounds.Q5.Lower.Frontend.CodeHeadBoundsDouble
open Decide (carryNotEq carryNotMem denyEq denyMem)
variable {v u r x c l : Fin n}
attribute [local irreducible] Q5Bounds.Choice.SetForcing.Atomic.translate

theorem dropDouble (k : Force.extend f Γ Δ) {q : Fin m}
    (O : Force.Preorder Γ w) (vp : Pf Γ (Force.valid w p) 512)
    (vq : Pf Δ (Force.valid (w.map f) q) 512)
    (qp : Pf Δ (edge (w.map f) q (f p)) e)
    (h : Pf Γ (doubleAt w p u v z) d) :
    Pf Δ (doubleAt (w.map f) q (f u) (f v) (f z)) (max d (max e (2^239))+210) := by
  let Φ := edge (w.map f) q (f p)
  have i : Force.extend f Γ (Φ :: Δ) := fun _ h => .tail _ (k _ h)
  have ans := Normal.Double.carryBelow i O vp (Order.extra Φ vq) (get List.mem_cons_self) h
  apply (qp.cut ans).enlarge _ (by omega)
  have sm : depth (doubleAt (w.map f) q (f u) (f v) (f z)) ≤ 640 :=
    (Source.Forcing.Realize.Critical.forceDepth (doubleton (0:Fin 3) 1 2) q
      (f w.carrier) (f w.order) (three (f u) (f v) (f z))).trans (by decide +kernel)
  have h : depth Φ ≤ 100 := by unfold Φ edge entry; simp only [GraphKit.depth_ex,GraphKit.depth_and,depth]; exact of_decide_eq_true rfl
  simp only [price,depth,K, show edge (w.map f) q (f p) = Φ from rfl]
  omega

theorem flipEq (A : Foundation.Data Γ w) (vp : Pf Γ (Force.valid w p) 512)
    (eq : Pf Γ (eqAt w p x y) d) : Pf Γ (eqAt w p y x) (max d (2^244)+4) := by
  have j := Force.addContext Γ (eqAt w p x y)
  have v := carryValid j vp
  have h := (A.map j).symmetry (x:=x) (y:=y) v (get List.mem_cons_self)
  apply (eq.cut h).enlarge _ (by unfold Force.T; omega)
  have l := Atoms.EqLogic.eqDepth w p x y
  have r := Atoms.EqLogic.eqDepth w p y x
  change max (max K (price ((eqAt w p x y).imp (eqAt w p y x)))) K ≤ K
  simp only [K,price,depth]; omega

/-- Every member of a Kuratowski pair contains the left coordinate. -/
theorem common (A : Foundation.Data Γ w) (O : Force.Preorder Γ w)
    (vp : Pf Γ (Force.valid w p) 512) (law : Pf Γ (doubleAt w p u v z) d)
    (mem : Pf Γ (memAt w p x z) d) (a : Pf Γ (memAt w p y u) d)
    (b : Pf Γ (memAt w p y v) d) :
    Pf Γ (memAt w p y x) (max d (2^245)+1000) := by
  unfold memAt
  refine pad (Decide.regular (d:=max d (2^245)+940) (σ:=two y x)
    A vp (.mem 0 1) (by decide) ?_) (by unfold Force.T; omega)
  intro m Δ f i q vq qp no
  rw [SetArithmetic.two_map] at no
  have outer := Normal.Double.carryBelow i O vp vq (pad qp (by decide)) law
  have c := lower (A.map i) (carryValid i vp) vq qp (carryMem i mem)
  refine pad (splitMember (e:=max d (2^245)+800)
    (A.map i) (O.map i) vq outer c ?_) (by unfold Force.T; omega)
  intro l Ξ g j r vr rq split
  have ij := comp i j
  have U := A.map ij
  have hq := carryValid j vq
  have hqp := carryEdge j qp
  have rp := chainJoin (O.map ij) (carryValid ij vp) hq vr rq hqp
  have use {t : Fin n} (a' : Pf Γ (memAt w p y t) d)
      (et : Pf Ξ (eqAt (w.map (g ∘ f)) r (g (f x)) (g (f t))) 512) := by
    have h := lower U (carryValid ij vp) vr rp (carryMem ij a')
    have yes := Decide.transport U vr (ap (U.here.refl _ _) vr) (U.symmetry vr et) h
    exact pad (denyMem vr rq (carryNotMem j no) yes)
      (show _ ≤ max d (2^245)+800 by unfold Force.T; omega)
  exact split.elim (use a) (use b)

theorem singleton (A : Foundation.Data Γ w) (O : Force.Preorder Γ w)
    (vp : Pf Γ (Force.valid w p) 512) (law : Pf Γ (doubleAt w p u u z) d)
    (mem : Pf Γ (memAt w p x z) h) : Pf Γ (eqAt w p x u) (max (max d h) (2^245)+560) := by
  unfold eqAt
  refine pad (Decide.regular (d:=max (max d h) (2^245)+500) (σ:=two x u)
    A vp (.eq 0 1) (by decide) ?_) (by unfold Force.T; omega)
  intro m Δ f i q vq qp no
  rw [SetArithmetic.two_map] at no
  have law' := Normal.Double.carryBelow i O vp vq (pad qp (by decide)) law
  have c := lower (A.map i) (carryValid i vp) vq qp (carryMem i mem)
  refine pad (splitMember (e:=2^241)
    (A.map i) (O.map i) vq law' c ?_) (by unfold Force.T; omega)
  intro l Ξ g j r vr rq split
  exact pad (denyEq vr rq (carryNotEq j no) (split.elim id id)) (by decide)

/-- Every possible second coordinate belongs to the inner doubleton.
For the singleton alternative, first identify it with the left
coordinate, which itself belongs to that doubleton. -/
theorem covered (A : Foundation.Data Γ w) (O : Force.Preorder Γ w)
    (vp : Pf Γ (Force.valid w p) 512) (law : Pf Γ (doubleAt w p u v z) d)
    (one : Pf Γ (doubleAt w p a a u) d) (both : Pf Γ (doubleAt w p a b v) d)
    (mem : Pf Γ (memAt w p x z) d) (h : Pf Γ (memAt w p y x) d) :
    Pf Γ (memAt w p y v) (max d (2^245)+3000) := by
  unfold memAt
  refine pad (Decide.regular (d:=max d (2^245)+2900) (σ:=two y v)
    A vp (.mem 0 1) (by decide) ?_) (by unfold Force.T; omega)
  intro m Δ f i q vq qp no
  rw [SetArithmetic.two_map] at no
  have outer := Normal.Double.carryBelow i O vp vq (pad qp (by decide)) law
  have c := lower (A.map i) (carryValid i vp) vq qp (carryMem i mem)
  refine pad (splitMember (e:=max d (2^245)+2700)
    (A.map i) (O.map i) vq outer c ?_) (by unfold Force.T; omega)
  intro l Ξ g j r vr rq split
  have ij := comp i j
  have U := A.map ij
  have J := O.map ij
  have hq := carryValid j vq
  have hqp := carryEdge j qp
  have hp := carryValid ij vp
  have rp := chainJoin J hp hq vr rq hqp
  have mem' := lower U hp vr rp (carryMem ij h)
  have refl := ap (U.here.refl r (g (f y))) vr
  have deny := carryNotMem j no
  rcases split with eq | eq
  · have yes := Decide.transport U vr refl eq mem'
    have one' := dropDouble ij O vp vr rp one
    have same := pad (singleton U J vr one' yes)
      (show _ ≤ max d (2^245)+1500 by unfold Force.T; omega)
    have left := hasMember A O vp both (.inl rfl)
    have left' := pad (lower U hp vr rp (carryMem ij left))
      (show _ ≤ max d (2^245)+520 by unfold Force.T; omega)
    have rev := pad (flipEq U vr same) (show _ ≤ max d (2^245)+1520 by omega)
    have result := Decide.transport U vr rev (ap (U.here.refl _ _) vr) left'
    exact pad (denyMem vr rq deny result) (by unfold Force.T; omega)
  · exact pad (denyMem vr rq deny (Decide.transport U vr refl eq mem')) (by unfold Force.T; omega)

end Inject
end Short
end Dependent.Transition
end Q5Bounds.Frontend.SetProof.HeadForcing
end

