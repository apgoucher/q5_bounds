import Q5Bounds.Q5.Lower.Frontend.CodeInitialFourLaws
import Q5Bounds.Q5.Lower.Frontend.CodeInitialDomain

/-! # One graph supplies the full stage certificate -/
noncomputable section
namespace Q5Bounds.Frontend.SetProof.GraphCollect.Assemble.Gap.Initial
open Q5Bounds.Q5.Lower
open LaverWA0 VonNeumannArithmetic
open CodeInduction
open SetArithmetic (rename three)
open GraphKit
open Force (Pf pad)
open Measure.Pinned (registered image)
open Order.Compose (done)
open Q5Bounds.Theory (transitiveFormula)
open Q5Bounds.DoughertyJech.Embeddings
open Relations (Basic subF resultF certificateFormula)
open private Relations.domainF Relations.membershipF from Q5Bounds.Embeddings.Certificate
open private Line.rename_and from Q5Bounds.Q5.Lower.Frontend.CodeLineTheory
variable {n : Nat} {Γ : List (HF.Formula n)} {E U W : Fin n}

theorem certificateSize : depth certificateFormula ≤ 150 := by
  have p : depth (transitiveFormula (0 : Fin 3)) ≤ 20 := by decide
  have q : depth Relations.domainF ≤ 100 := by decide +kernel
  have r : depth Relations.membershipF ≤ 100 := by decide +kernel
  have t := operationsSize
  simp only [certificateFormula,depth_and]
  omega

theorem certificate (tr : Pf Γ (transitiveFormula U) (2^230))
    (fn : Pf Γ (functional E) 0) (edge : Pf Γ (entry E U W) 1200)
    (relate : Pf Γ (registered E (.move (.mem 0 1 : HF.Formula 2))) 0)
    (subsets : Pf Γ (registered E (.move (subF 0 1 : HF.Formula 2))) 0)
    (laws : ∀ op : Basic, Pf Γ (registered E (.move (resultF op 0 1 2 3 : HF.Formula 4))) 0)
    (total : ∀ {m} {Δ : List (HF.Formula m)} {f : Fin n → Fin m}, Force.extend f Γ Δ →
      ∀ A, Pf Δ (subF (f U) A) 0 → Pf Δ (image (f E) A) (2^230)) :
    Pf Γ (rename (three U W E) certificateFormula) (2^231) := by
  have a := done (domain fn edge relate subsets total)
  have b := done (membership W relate U)
  have c := done (operations edge laws)
  have g := (done tr).leftRight (a.leftRight (b.leftRight c))
  have t : depth (rename (three U W E) certificateFormula) ≤ 430 :=
    (depth_rename ..).le.trans (certificateSize.trans (by decide))
  simp only [certificateFormula,Line.rename_and] at t ⊢
  exact pad (g t) (by decide)

end Q5Bounds.Frontend.SetProof.GraphCollect.Assemble.Gap.Initial
end
