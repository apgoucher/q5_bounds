import Q5Bounds.Q5.Lower.Frontend.ForcingMeasurePinBase
import Q5Bounds.Q5.Lower.Frontend.CodeComposeStep
import Q5Bounds.Q5.Lower.Frontend.CodeSetOrder

/-! # One history suffices for the two joint refinement edges

The diagonal at the early condition d is essential. The final site's
order relation uses this second record as well as the step from t to d.
-/
noncomputable section
namespace Q5Bounds.Frontend.SetProof.Measure.Pinned
open Q5Bounds.Q5.Lower
open LaverWA0 VonNeumannArithmetic
open GraphKit (depth depth_ex depth_and depth_rename)
open SetArithmetic (rename)
open Prepared.Bearing
open Force (Site Laws Pf K T B tr N valid edge named extend carry carryTr carryValid carryEdge)

variable {n m r h : Nat} {Γ : List (HF.Formula n)} {Δ : List (HF.Formula m)}
  {f : Fin n → Fin m} {E F : Site n} {e p q c d t y : Fin n}
  {a : HF.Formula r} {σ τ : Fin r → Fin n}

open GraphKit.Orders (stepF relationF carrierF dep_relation)
open private Order.recordFits from Q5Bounds.Q5.Lower.Frontend.CodeOrderCompose
open private Order.spec from Q5Bounds.Q5.Lower.Frontend.CodeSetOrderRead

variable {g b u v : Fin n}

private theorem readStep (hist : Pf Γ (Order.history g b) 0)
    (step : Pf Γ (stepF g b u v) (2^200+230)) :
    Pf Γ (relationF b u v) (2^200+266) :=
  Order.introduce (hist.andI step (Order.recordFits ..))

theorem jointOfSteps (F : Site n) (frame : Order.Frame Γ b F.carrier F.order)
    (pairs : Order.pairLaw n ∈ Γ) (hist : Pf Γ (Order.history g b) 0)
    (tq : Pf Γ (stepF g b t q) (2^200)) (td : Pf Γ (stepF g b t d) (2^200))
    (dd : Pf Γ (stepF g b d d) (2^200)) (qq : Pf Γ (stepF g b q q) 0) :
    Pf Γ (joint F q d) (2^200+600) := by
  have tt := readStep hist (Order.Compose.stepSelf tq)
  have left := frame.write pairs (readStep hist (Force.pad tq (by decide)))
    (readStep hist (Force.pad qq (by decide)))
  have right := frame.write pairs (readStep hist (Force.pad td (by decide)))
    (readStep hist (Force.pad dd (by decide)))
  have a := (Order.spec frame.carrier t
    (show depth carrierF ≤ 420 from (dep_relation 1 0 0).trans (by decide))).2
  rw [Order.renameCarrier] at a
  have vt := Force.ap a tt
  have links := left.andI right (of_decide_eq_true rfl)
  have both := vt.andI links (of_decide_eq_true rfl)
  refine Force.pad (Deriv.exI (p:=together (F.map Fin.succ) 0 q.succ d.succ)
    t (d:=2^200+570) ?_ (of_decide_eq_true rfl)) (by decide)
  exact both

end Q5Bounds.Frontend.SetProof.Measure.Pinned
end
