import Q5Bounds.Q5.Lower.Frontend.CodeHeadActivation

/-! # Forced equality for the normal form without a name-domain premise -/
noncomputable section
namespace Q5Bounds.Frontend.SetProof.HeadForcing
open Q5Bounds.Q5.Lower
open LaverWA0 VonNeumannArithmetic
open CodeInduction CodeInduction.ForcedFinish
open SetArithmetic (rename two three)
open GraphKit (depth depth_and depth_ex depth_rename)
open Force (Pf K Site get pad ap carry comp checkAt edge carryEdge carryValid)
open Atoms.EqLogic (active eqAt memAt carryActive carryEq)
open Foundation (carryMem)
open Order.Compose (Hit Goal done)
open private Line.rename_and Line.rename_ex Line.rename_comp
  from Q5Bounds.Q5.Lower.Frontend.CodeLineTheory
variable {n m d e : Nat} {Γ : List (HF.Formula n)} {Δ : List (HF.Formula m)}
  {w : Site n} {f : Fin n → Fin m} {Ω : List (HF.Formula 1)}
  {C D p q r t B s y x h a v b U J H z : Fin n} {Q : HF.Formula n}
open Search.Reflection.Operation.Forward.Joint
open Search.Reflection.Operation.Forward.Joint.Lookup.Listing
open Power.Recode (positive positiveMap positiveSize consequence consequenceMap consequenceSize)
open Decide
open Atoms.EqLogic (activeDepth included carryIncl)
open Order.Compose (sub)
variable {u c q0 : Fin n}
local notation "op" => VonNeumannArithmetic.ordered

namespace Normal
open Atoms.EqLogic (liftLower introLower selectChild liftChild introChild)
open private lower from Q5Bounds.Q5.Lower.Frontend.CodeSiteRankDown
open private Power.Recode.equality from Q5Bounds.Q5.Lower.Frontend.CodeSiteRankPowerComparison

theorem includeVia {cost : Nat}
    (body : ∀ {m : Nat} {Δ : List (HF.Formula m)} {f : Fin n → Fin m},
      Force.extend f Γ Δ → ∀ t x, Pf Δ (Force.valid (w.map f) t) 512 →
      Pf Δ (edge (w.map f) t (f q0)) 512 → Pf Δ (Atoms.EqLogic.active (w.map f) t x (f y)) 512 →
      Pf Δ (memAt (w.map f) t x (f z)) cost) :
    Pf Γ (included w q0 y z) (cost+14) := by
  have i := liftLower Γ w q0
  have j := liftChild (Atoms.EqLogic.lower Γ w q0) (w.map Fin.succ) 0 y.succ
  have v : Pf (Atoms.EqLogic.lower Γ w q0) (Force.valid (w.map Fin.succ) 0) 512 :=
    get (.tail _ List.mem_cons_self)
  have r : Pf (Atoms.EqLogic.lower Γ w q0) (edge (w.map Fin.succ) 0 q0.succ) 512 :=
    get List.mem_cons_self
  have k := comp i j
  have v' := carryValid j v
  have act : Pf (selectChild (Atoms.EqLogic.lower Γ w q0) (w.map Fin.succ) 0 y.succ)
      (Atoms.EqLogic.active ((w.map Fin.succ).map Fin.succ) (Fin.succ 0) 0 y.succ.succ) 512 :=
    get List.mem_cons_self
  have b := body k (Fin.succ 0) 0 v' (carryEdge j r) act
  have ch := introChild (Γ:=Atoms.EqLogic.lower Γ w q0) (w:=w.map Fin.succ)
    (q:=0) (x:=y.succ) (y:=z.succ) b
  exact introLower (Γ:=Γ) (w:=w) (p:=q0) (x:=y) (y:=z) ch

attribute [local irreducible] memAt Atoms.EqLogic.active Force.valid edge

theorem Sheet.reverse (h : Sheet Γ w q0 y u H z) (E : Order.EqEnv Γ)
    (O : Force.Preorder Γ w) : Pf Γ (included w q0 z y) (2^247+14) := by
  apply includeVia
  intro m Δ f i t x vt tq act
  have k := (h.map i).sound (E.map i) (O.map i) vt act
  have k := Hit.mk k ((consequenceSize ..).trans (by decide))
  unfold consequence at k
  exact pad (ap k.right.pf tq) (by decide)

private theorem hit (h : Sheet Γ w q0 y u H z)
    (A : Foundation.Data Γ w) (O : Force.Preorder Γ w)
    (pair : Order.pairLaw n ∈ Γ) (R : Space Γ w u H)
    (vq : Pf Γ (Force.valid w q0) 512)
    (vt : Pf Γ (Force.valid w t) 512)
    (vr : Pf Γ (Force.valid w r) 512)
    (tq : Pf Γ (edge w t q0) 512)
    (rt : Pf Γ (edge w r t) 512)
    (no : Pf Γ (notMem w r x z) 512)
    (xy : Pf Γ (memAt w t x y) (2^245))
    (xu : Pf Γ (memAt w t x u) (2^247+2^245)) :
    Pf Γ .bot (2^247+2^245+256) := by
  have rq := Foundation.chain A (pad vq (by decide)) (pad vt (by decide))
    (pad vr (by decide)) rt tq
  refine pad (Foundation.witness (k:=2^247+2^244) xu vr rt ?_) (by decide)
  intro k Δ f i p b vp pr act eq
  have D := A.map i
  have vt' := carryValid i vt
  have vr' := carryValid i vr
  have pt := Foundation.chain D (pad vt' (by decide)) (pad vr' (by decide))
    (pad vp (by decide)) pr (carryEdge i rt)
  have pq := Foundation.chain D (pad (carryValid i vq) (by decide)) (pad vr' (by decide))
    (pad vp (by decide)) pr (carryEdge i rq)
  have by' := Decide.transport D vp eq (ap (D.here.refl p (f y)) vp)
    (lower D vt' vp pt (carryMem i xy))

  have b' := (h.map i).write (O.map i) D (Graph.carryPair i pair) (R.map i) vp
    (pad pq (by decide)) act (pad by' (by decide))
  have e := Force.addContext Δ (Atoms.EqLogic.active (w.map f) p b (f z))
  have v := carryValid e vp
  have m := assignChild (z:=f z) (D.map e) v (get List.mem_cons_self) (carryEq e eq)
  have no' := carryNotMem (comp i e) no
  have bad := denyMem v (carryEdge e pr) no' m
  exact pad (bad.inlineProof b') (by decide)

/-- Extensional equality is forced already at the given head.
The input name need not be in a bounded hierarchy of names. -/
theorem Sheet.equal (h : Sheet Γ w q0 y u H z) (E : Order.EqEnv Γ)
    (O : Force.Preorder Γ w) (A : Foundation.Data Γ w)
    (pair : Order.pairLaw n ∈ Γ) (R : Space Γ w u H)
    (vq : Pf Γ (Force.valid w q0) 512)
    (inc : Pf Γ (included w q0 y u) Atoms.EqLogic.H) :
    Pf Γ (eqAt w q0 y z) (2^247+2^246+24) := by
  refine Power.Recode.equality A vq (includeVia ?_) (h.reverse E O)
  intro m Δ f i t x vt tq act
  have D := A.map i
  have xu := Atoms.EqLogic.atChild
    (Atoms.EqLogic.atLower (carryIncl i inc) vt (pad tq (by decide))) (pad act (by decide))
  have xy := childMember D vt act
  unfold memAt
  refine pad (Decide.regular (d:=2^247+2^245+256)
    (σ:=two x (f z)) D vt (.mem 0 1) (by decide) ?_) (by decide)
  intro k Ξ g j r vr rt no
  rw [SetArithmetic.two_map] at no
  have l := comp i j
  exact hit (q0:=g (f q0)) (x:=g x) (t:=g t) (r:=r) (h.map l) (A.map l) (O.map l)
    (Graph.carryPair l pair) (R.map l) (carryValid l vq) (carryValid j vt) vr
    (carryEdge j tq) rt no (pad (carryMem j xy) (by decide)) (pad (carryMem j xu) (by decide))
end Normal
end Q5Bounds.Frontend.SetProof.HeadForcing
end
