import Q5Bounds.Q5.Lower.Frontend.ForcingHeadSiteDC

/-! # Order witnesses at every retained stage

The last two stages require five projections from the six-stage
conjunction, in addition to the projection from the matrix. Reading
the good-head condition and its order adds three more projections.
-/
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
open private Line.rename_comp Line.rename_and Line.rename_ex
  from Q5Bounds.Q5.Lower.Frontend.CodeLineTheory
open private matrixDepth Bearing.project from Q5Bounds.Q5.Lower.Frontend.ForcingBearingGraph
open private room from Q5Bounds.Q5.Lower.Frontend.ForcingBearingRead
open Q5Bounds.Frontend.SetProof.Order
open private Given Given.mk Given.left Given.right Given.split
  from Q5Bounds.Q5.Lower.Frontend.CodeOrderRegular

variable {n : Nat} {Γ : List (HF.Formula n)} {a : Fin 8 → Fin n}

private theorem retainedHead (h : Pf Γ (rename a matrix) 0)
    (x : Fin 8) (lo : 1 ≤ x.val) (hi : x.val ≤ 6) :
    Pf Γ (rename a (Premise.atIndex goodHead x)) 192 := by
  have t := Given.mk h
    ((depth_rename a matrix).le.trans (matrixDepth.trans (by decide)))
  have b := Given.split (Given.left (Given.split t))
  have c := Given.split (Given.right b)
  have d := Given.split (Given.right c)
  have e := Given.split (Given.right d)
  have f := Given.split (Given.right e)
  have cases : x = 1 ∨ x = 2 ∨ x = 3 ∨ x = 4 ∨ x = 5 ∨ x = 6 := by omega
  rcases cases with rfl | rfl | rfl | rfl | rfl | rfl
  · exact pad (Bearing.project (Given.left b)).2.1 (by decide)
  · exact pad (Bearing.project (Given.left c)).2.1 (by decide)
  · exact pad (Bearing.project (Given.left d)).2.1 (by decide)
  · exact pad (Bearing.project (Given.left e)).2.1 (by decide)
  · exact (Bearing.project (Given.left f)).2.1
  · exact (Bearing.project (Given.right f)).2.1

theorem orderAt (h : Pf Γ (rename a matrix) 0) (x : Fin 8)
    (lo : 1 ≤ x.val) (hi : x.val ≤ 6) :
    Pf Γ (ex (ex (rename (three 0 1 (a x).succ.succ) orderBody))) 256 := by
  let f := fun _ : Fin 1 => a x
  have v := retainedHead h x lo hi
  rw [Premise.atIndex,Line.rename_comp] at v
  have sm := (depth_rename f goodHead).le.trans Critical.goodHeadDepth
  change Pf Γ (rename f (andF Orders.limitStage (ex (ex orderBody)))) 192 at v
  change depth (rename f (andF Orders.limitStage (ex (ex orderBody)))) ≤ 550 at sm
  rw [Line.rename_and] at sm v
  have k := v.right ((Nat.le_add_right _ 64).trans (room sm (by decide)))
  rw [Line.rename_ex,Line.rename_ex] at k
  have eq : Fin.cases (0 : Fin (n+2)) (Fin.succ ∘ Fin.cases 0 (Fin.succ ∘ f)) =
      three 0 1 (a x).succ.succ := by
    funext i
    exact Fin.cases rfl (Fin.cases rfl (Fin.cases rfl (fun j => j.elim0))) i
  rw [eq] at k
  exact pad k (by decide)

end Q5Bounds.Frontend.SetProof.Prepared.Bearing.HeadSite
end
