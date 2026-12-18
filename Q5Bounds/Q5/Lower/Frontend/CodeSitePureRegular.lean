import Q5Bounds.Q5.Lower.Frontend.CodeSitePureInduction
import Q5Bounds.Q5.Lower.Frontend.CodeSitePureLift
import Q5Bounds.Q5.Lower.Frontend.CodeSiteTarget

/-! # Force the ambient law at the actual site and specialise it to the chosen rank -/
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

open Prepared.Tag
open Prepared.Bearing.HeadSite (expanded)
open Measure.Pinned (targetSite)
open Force (Bundle tr)
open private Line.downF Line.powersF Line.commonF Line.omegaF
  from Q5Bounds.Q5.Lower.Frontend.CodeRegion

open private basis from Q5Bounds.Q5.Lower.Frontend.CodeSiteRankDown
open Prepared.Bearing.HeadSite.Five (keptInitial)
open Order.Compose.Joint.Ordinals (headClosed)
open Regularity (registration instanceAt)

attribute [local irreducible] Force.tr

theorem ambientInduction (paid : closedAtInput registration.sentence ∈ Ω) :
    Ambient Ω Core.ambientInd := by
  intro n Γ α e U W M u
  have c := (headClosed (setupTheory (Prepared.Bearing.HeadSite.Five.initial (site Ω)))).map e
  have reg : Order.closed n registration.sentence ∈ Γ :=
    c _ (setupKept (keptInitial (retained (.tail _ (.tail _ paid)))))
  unfold Core.ambientInd
  refine Decide.forallI (d:=Foundation.D+30) (of_decide_eq_true rfl) ?_
  intro m Δ f i x _
  have reg' : Order.closed m registration.sentence ∈ Δ := by
    have r := i _ reg
    rw [Order.closed, Line.rename_comp,show f ∘ (Fin.elim0 : Fin 0 → Fin n) = Fin.elim0
      from funext (fun j => j.elim0)] at r
    exact r
  exact Foundation.forceInduction ((basis e).map i) (of_decide_eq_true rfl)
    (instanceAt ((u.map i).data.low.ground.equality) reg' _ _) _

theorem foundation (paid : closedAtInput registration.sentence ∈ Ω) :
    Test Ω (closedAt (PureZFCore.sentence .foundation)) :=
  Core.liftAmbient Core.foundation (by decide +kernel) (ambientInduction paid)

end Q5Bounds.Frontend.SetProof.Search.Reflection.Operation.Forward.Joint.Lookup.Listing
end
