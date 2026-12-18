import Q5Bounds.Q5.Lower.Frontend.CodeSiteRankBoundary
import Q5Bounds.Q5.Lower.Frontend.CodeDecideRegular

/-! # Forced transitivity of the listed rank

The two membership witnesses can appear at successive refinements.
At the first refinement transport the inner membership to the actual
low name. At the second, force the low child into the listing, using
equality at that same condition to return to the original argument.
-/
noncomputable section
namespace Q5Bounds.Frontend.SetProof.Search.Reflection.Operation.Forward.Joint.Lookup.Listing
open Q5Bounds.Q5.Lower
open LaverWA0 VonNeumannArithmetic
open CodeInduction
open SetArithmetic (rename two)
open GraphKit (depth depth_and depth_ex depth_rename)
open Order.Compose (Hit Goal done level)
open Force (Pf K T Site named get ap pad carry comp)
open Decide
open Decide.CheckSeparation (describe takeTest useFilter carryDescription)
open private Line.rename_and Line.rename_ex Line.rename_comp
  from Q5Bounds.Q5.Lower.Frontend.CodeLineTheory
variable {n m d h : Nat} {Γ : List (HF.Formula n)} {Δ : List (HF.Formula m)}
  {w : Site n} {f : Fin n → Fin m} {Ω : List (HF.Formula 1)}
  {W κ L b M U x y c p : Fin n} {q : HF.Formula n}
open Measure.Pinned (targetSite)
open Prepared.Bearing.HeadSite (expanded)
open Atoms.EqLogic (memAt)
open Force (carryValid carryEdge tr)
open Foundation (carryMem)
open private Line.downF from Q5Bounds.Q5.Lower.Frontend.CodeRegion
variable {α : Fin 19 → Fin n} {s r t z : Fin n}

private theorem basis (e : Force.extend α (expanded (target (site Ω))) Γ) :
    Foundation.Data Γ (targetSite α) :=
  Measure.Pinned.siteAt e
    (setupSite (collectionInputs (Operation.base (full (Joint.augment (baseList (site Ω)))))))

private theorem lower (A : Foundation.Data Γ w)
    (vp : Pf Γ (Force.valid w p) 512) (vt : Pf Γ (Force.valid w t) 512)
    (e : Pf Γ (Force.edge w t p) d) (b : Pf Γ (memAt w p x y) h) :
    Pf Γ (memAt w t x y) (max T (max d h)+4) := by
  have l := (Force.Laws.here A.order).down (r:=2) (.mem 0 1) p t (two x y)
  exact pad (ap (ap (ap (ap l vp) vt) e) b) (by unfold T; omega)

private theorem descend (e : Force.extend α (expanded (target (site Ω))) Γ)
    (u : Universe Γ α U W M)
    (a : Inside Γ (targetSite α) (α 12) z (57+2^120))
    (vr : Pf Γ (Force.valid (targetSite α) r) 512)
    (vt : Pf Γ (Force.valid (targetSite α) t) 512)
    (rt : Pf Γ (Force.edge (targetSite α) t r) 512)
    (no : Pf Γ (notMem (targetSite α) r y U) 512)
    (g : Pf Γ (memAt (targetSite α) t y z) (2^245)) :
    Pf Γ .bot (2^248) := by
  have A := basis e
  have self := Force.self A.order (pad vt (by decide))
  refine pad (Foundation.witness (k:=2^247) g (pad vt (by decide)) self ?_) (by decide)
  intro m Δ f i p j vp pt act eq
  have B := A.map i
  have edge := Force.join B.order (pad (carryValid i vr) (by decide))
    (pad (carryValid i vt) (by decide)) (pad vp (by decide)) (pad pt (by decide))
    (pad (carryEdge i rt) (by decide))
  have l := (a.map i).child (u.map i).data act
  have yes := (u.map i).force (comp e i) l vp
  have answer := Decide.transport B vp (B.symmetry vp eq)
    (ap (B.here.refl p (f U)) vp) yes
  exact pad (denyMem vp edge (carryNotMem i no) answer) (by decide)

theorem under (e : Force.extend α (expanded (target (site Ω))) Γ)
    (u : Universe Γ α U W M)
    (vp : Pf Γ (Force.valid (targetSite α) p) 512)
    (vs : Pf Γ (Force.valid (targetSite α) s) 512)
    (sp : Pf Γ (Force.edge (targetSite α) s p) 512)
    (parent : Pf Γ (memAt (targetSite α) p x U) 512)
    (child : Pf Γ (memAt (targetSite α) s y x) 512) :
    Pf Γ (memAt (targetSite α) s y U) (2^249+16) := by
  have A := basis e
  have par := lower A vp vs sp parent
  refine Decide.regular (d:=2^249) (σ:=two y U) A vs (.mem 0 1) (by decide) ?_
  intro m Δ f i r vr rs no
  rw [SetArithmetic.two_map] at no
  have sub := lower (A.map i) (carryValid i vs) vr rs (carryMem i child)
  refine pad (Foundation.witness (k:=2^248) (carryMem i par) vr rs ?_) (by decide)
  intro k Λ g j t z vt rt act eq
  have B := (A.map i).map j
  have l := lower B (carryValid j vr) vt rt (carryMem j sub)
  have h := Decide.transport B vt (ap (B.here.refl t (g (f y))) vt) eq l
  have u' := (u.map i).map j
  exact descend (comp e (comp i j)) u' (u'.read act) (carryValid j vr) vt rt
    (carryNotMem (x:=f y) (y:=f U) j no) (pad h (by decide))

end Q5Bounds.Frontend.SetProof.Search.Reflection.Operation.Forward.Joint.Lookup.Listing
end
