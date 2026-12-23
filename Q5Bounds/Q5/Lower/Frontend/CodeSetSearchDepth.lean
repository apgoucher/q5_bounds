import Q5Bounds.Q5.Lower.Frontend.CodeSetSearch

/-! # The ranks of the forcing and numerical witness principles -/
namespace Q5Bounds.Frontend.SetProof.Search
open Q5Bounds.Q5.Lower
open LaverWA0 VonNeumannArithmetic
open CodeInduction.ForcedFinish
open Q5Bounds.Choice.SetForcing
open Superhuge.GroundTransfer
open SetArithmetic (rename)
open GraphKit (depth depth_rename depth_and depth_ex)
open private CodeInduction.Line.rename_number from Q5Bounds.Q5.Lower.Frontend.CodeLineTheory
open private CodeInduction.Line.Ground.depth_bound
  from Q5Bounds.Q5.Lower.Frontend.CodeLineGround

variable {n : Nat} {u : HF.Formula 3}

private theorem numDepth (i : Fin n) : depth (number i) ≤ 1000 := by
  have a : depth (number (0 : Fin 1)) ≤ 1000 := by decide +kernel
  have h := depth_rename (fun _ : Fin 1 => i) (number 0)
  rw [CodeInduction.Line.rename_number] at h
  exact h.le.trans a

private theorem part (p : HF.Formula 3) (σ : Fin 3 → Fin 12) {q : HF.Formula 12}
    (h : depth (andF (rename σ p) q) ≤ 760) : depth p ≤ 760 := by
  rw [depth_and,depth_rename] at h
  omega

private theorem orderDepth : depth Link.orderF ≤ 760 :=
  part Link.orderF (SetArithmetic.three 1 2 3) Link.data_depth

private theorem numBound (p : HF.Formula (n+2)) :
    depth p ≤ depth (bothNat p) ∧ depth (bothNat p) ≤ depth p + 1024 := by
  have a := numDepth (0 : Fin (n+1))
  have b := numDepth (0 : Fin (n+2))
  simp only [bothNat,someNat,depth_ex,depth_and]
  omega

open private CodeInduction.Line.ScreenDepth.cost_eq from Q5Bounds.Q5.Lower.Frontend.CodeScreenedDepth

/-- Only the positive test occurs in the output sequent. Its size
can be bounded independently of the rejection test's theory codes. -/
theorem positiveCost : CodeInduction.Line.ScreenDepth.cost MatrixEval.check ≤ 2^32 := by
  rw [CodeInduction.Line.ScreenDepth.cost_eq]
  decide +kernel

theorem matrixDepth : depth (matrix MatrixEval.check) ≤ 2^41 := by
  apply (numBound (matrix MatrixEval.check)).1.trans
  have h := positiveCost
  have a := CodeInduction.Line.ScreenDepth.search_depth MatrixEval.check
  exact a.trans (by omega)

theorem matrixBound : depth (matrix MatrixEval.check) ≤ 2^250 :=
  matrixDepth.trans (by decide)

private theorem forceDepth (p : HF.Formula n) :
    depth (Restricted.test atomic p) ≤ 86 + 4 * depth p :=
  CodeInduction.Line.Ground.depth_bound _ _ _ _ _ _

private theorem checkedBound (h : depth u ≤ 2^250) : depth (checked u) ≤ 2^252 + 200 := by
  have a := forceDepth u
  have b := GraphKit.Checks.small
  simp only [checked,depth_ex,depth_and,depth_rename,depth]
  omega

theorem extractDepth (h : depth u ≤ 2^250) : depth (extractBody u) ≤ 2^253 := by
  have a := orderDepth
  have b := GraphKit.Checks.small
  have c := numDepth (5 : Fin 6)
  have d := forceDepth (bothNat u)
  have e := (numBound u).2
  have g := (numBound (checked u)).2
  have j := checkedBound h
  simp only [extractBody,depth,depth_rename]
  generalize depth Link.orderF = q at a ⊢
  generalize depth GraphKit.Checks.formula = r at b ⊢
  generalize depth (number (5 : Fin 6)) = s at c ⊢
  generalize depth (Restricted.test atomic (bothNat u)) = t at d ⊢
  generalize depth (bothNat (checked u)) = p at g ⊢
  generalize depth (checked u) = o at g j
  generalize depth (bothNat u) = l at d e
  generalize depth u = k at h e
  omega

theorem reflectDepth (h : depth u ≤ 2^250) : depth (reflectBody u) ≤ 2^253 := by
  have a := orderDepth
  have b := numDepth (3 : Fin 4)
  have c := numDepth (0 : Fin 5)
  have d := numDepth (0 : Fin 6)
  have e := checkedBound h
  simp only [reflectBody,pointwise,depth,depth_rename]
  omega

theorem checkedPrice (h : depth u ≤ 2^250) :
    price (bothNat (checked u)) + 128 ≤ 2^256 := by
  have a := checkedBound h
  have b := (numBound (checked u)).2
  rw [price]
  omega

theorem matrixPrice (h : depth u ≤ 2^250) :
    price (bothNat u) + 128 ≤ 2^256 := by
  have a := (numBound u).2
  rw [price]
  omega

end Q5Bounds.Frontend.SetProof.Search
