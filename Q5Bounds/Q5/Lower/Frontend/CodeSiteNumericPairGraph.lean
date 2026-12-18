import Q5Bounds.Q5.Lower.Frontend.CodeHistoryAgreementGround

/-! # Numerical witnesses belong to the emission region -/
noncomputable section
namespace Q5Bounds.Frontend.SetProof.Prepared.Comparison.Root.Proof.Scan
open Q5Bounds.Q5.Lower
open LaverWA0 VonNeumannArithmetic CodeInduction
open SetArithmetic (rename)
open GraphKit (depth depth_and depth_rename)
open HistoryAgreement.Graph (Ground)
open Strong (Pf pad fit ap)
open private Line.rename_and from Q5Bounds.Q5.Lower.Frontend.CodeLineTheory
variable {n : Nat} {Γ : List (HF.Formula n)} {U x : Fin n}

private theorem live (h : Ground Γ U) (a : AddSeed.Pf Γ (number x) 2048) :
    Pf Γ (.mem x U) 2050 := by
  have size : depth (rename (fun _ => U) Line.closedF) ≤ 950 := by
    rw [depth_rename]; decide +kernel
  have y := h.closed
  rw [Line.closedF,Line.rename_and,Line.rename_and] at y size
  have t := y.right (fit (by omega))
  rw [depth_and] at size
  have l : Pf Γ (.all (.imp (number 0) (.mem 0 U.succ))) 144 := t.left (fit (by omega))
  have v : Pf Γ ((number x).imp (.mem x U)) 146 :=
    (l.allE x).enlarge (of_decide_eq_true rfl) le_rfl
  exact pad (ap v (a.enlarge (by decide) le_rfl)) (by decide)

end Q5Bounds.Frontend.SetProof.Prepared.Comparison.Root.Proof.Scan
end
