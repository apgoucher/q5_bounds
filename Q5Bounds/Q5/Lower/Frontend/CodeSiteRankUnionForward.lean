import Q5Bounds.Q5.Lower.Frontend.CodeSiteRankUnionForwardWitness
import Q5Bounds.Q5.Lower.Frontend.CodeSiteRankUnionSpec

/-! # From membership in the union name to a member of the original set

Open membership only after a condition has denied all witnesses. Expand
the resulting active row there and use its intermediate name to refute
the denial. The representative equality descends through both steps.
-/
noncomputable section
namespace Q5Bounds.Frontend.SetProof.Search.Reflection.Operation.Forward.Joint.Lookup.Listing.Union
open Q5Bounds.Q5.Lower
open LaverWA0 VonNeumannArithmetic
open CodeInduction
open SetArithmetic (rename three)
open Force (Pf T Site tr ap pad carry comp carryValid carryEdge carryTr)
open Decide
open Atoms.EqLogic (memAt eqAt carryEq)
open Measure.Pinned (targetSite)
open Prepared.Bearing.HeadSite (expanded)
open private basis from Q5Bounds.Q5.Lower.Frontend.CodeSiteRankDown
variable {n : Nat} {Γ : List (HF.Formula n)} {Ω : List (HF.Formula 1)}
  {α : Fin 19 → Fin n} {a x z t u W M U : Fin n}
attribute [local irreducible] memAt eqAt

theorem forward (e : Force.extend α (expanded (target (site Ω))) Γ)
    (h : Universe Γ α U W M) (rows : Expand Γ (targetSite α) u z)
    (l : Inside Γ (targetSite α) (α 12) u (57+2^120))
    (vt : Pf Γ (Force.valid (targetSite α) t) 512)
    (xu : Pf Γ (eqAt (targetSite α) t x u) (2^245))
    (m : Pf Γ (memAt (targetSite α) t a z) 512) :
    Pf Γ (tr (targetSite α) t (three a x U) query) (2^248) := by
  unfold query Core.inside
  refine pad (belowI (d:=2^247+2^243+160) (of_decide_eq_true rfl) ?_) (by decide)
  intro b Δ f i q vq qt no
  rw [SetArithmetic.three_map] at no
  have A := (basis e).map i
  have eq := A.lowerEq (carryValid i vt) vq qt (carryEq i xu)
  refine pad (Foundation.witness (k:=2^247+2^243) (Foundation.carryMem i m) vq qt ?_) (by decide)
  intro c Θ g j r y vr rq active ay
  have lower := (A.map j).lowerEq (carryValid j vq) vr rq (carryEq j eq)
  refine rows (comp i j) r y vr active (d:=2^247) ?_
  intro d Ξ k w v left right
  have ext := comp (comp i j) w
  have deny := carryTr (comp j w) no
  rw [SetArithmetic.three_map] at deny
  exact denyWitness (comp e ext) (h.map ext) (l.map ext) (by decide)
    (carryValid w vr) (carryEdge w rq) (pad (carryEq w lower) (by decide))
    (carryEq w ay) left right deny

end Q5Bounds.Frontend.SetProof.Search.Reflection.Operation.Forward.Joint.Lookup.Listing.Union
end
