import Q5Bounds.Q5.Lower.Frontend.ForcingHeadSite

/-! # Specializing the order’s dependent choice law at a coordinate -/
noncomputable section
namespace Q5Bounds.Frontend.SetProof.Prepared.Bearing.HeadSite
open Q5Bounds.Q5.Lower
open LaverWA0 VonNeumannArithmetic
open CodeInduction CodeInduction.ForcedFinish
open Source.Forcing Source.Forcing.Realize
open Q5Bounds.Choice.SetForcing
open SetArithmetic (rename two three)
open GraphKit
open Force
open private Line.rename_comp Line.rename_and
  from Q5Bounds.Q5.Lower.Frontend.CodeLineTheory

open private Line.rename_ex from Q5Bounds.Q5.Lower.Frontend.CodeLineTheory
open private room from Q5Bounds.Q5.Lower.Frontend.ForcingBearingRead

variable {n d e : Nat} {Γ : List (HF.Formula n)} {a r u σ : Fin n}

/-- Slots are carrier, order and head. -/
def orderBody : HF.Formula 3 :=
  andF (rename (two 0 2) (Orders.setF Orders.carrierF))
    (andF (rename (two 1 2) (Orders.setF Orders.edgeF)) dcOrder)

private theorem bounds : depth orderBody ≤ 550 ∧ depth dcOrder ≤ 550 := by
  have h := Critical.goodHeadDepth
  change depth (andF Orders.limitStage (ex (ex orderBody))) ≤ 550 at h
  rw [depth_and,depth_ex,depth_ex] at h
  have x : depth orderBody ≤ 550 := by omega
  refine ⟨x,?_⟩
  rw [orderBody,depth_and,depth_and] at x
  omega

/-- The head assertion forces DC in the whole head order. Its check
name is existentially linked to the specified coordinate. -/
theorem atCoordinate (h : Pf Γ (rename (three a r u) dcOrder) d)
    (lt : Pf Γ (.mem σ u) e) (coord : Pf Γ (Orders.coordinateF σ) e) :
    Pf Γ (ex (andF (inputAt 0 σ.succ)
      (rename (three a.succ r.succ 0) allForceDC))) (max d e+4) := by
  have sm := (depth_rename (three a r u) dcOrder).le.trans bounds.2
  rw [dcOrder,rename] at h sm
  have k := (h.allE σ).enlarge
    (max_le le_rfl ((Nat.le_add_right _ 64).trans (room sm (by decide)))) le_rfl
  simp only [rename,Orders.coordinateF,Line.rename_ex,Line.rename_and,
    Line.rename_comp,SetArithmetic.three_map] at k
  exact pad (ap (ap k lt) coord) (by omega)

end Q5Bounds.Frontend.SetProof.Prepared.Bearing.HeadSite
end
