import Q5Bounds.Q5.Lower.Frontend.CodeSiteNumericTrackSuccBase
import Q5Bounds.Q5.Lower.Frontend.CodeSiteNumericProjectGuards

/-! # Matching separate evaluations of the zero and one literals -/
noncomputable section
namespace Q5Bounds.Frontend.SetProof.Prepared.Comparison.Root.Proof.Scan.Truth
open Q5Bounds.Q5.Lower
open LaverWA0 VonNeumannArithmetic CodeInduction
open SetArithmetic (rename three)
open Strong (Pf K pad carry ap get extra)
open Source.Forcing.Arithmetic.Test (pairF numeralF)
open GraphKit (depth depth_rename)
open Search.Reflection.Operation.Forward.Joint (adjoinF)
open Row.Rejection.Trail (Fits done)
open private Line.rename_plus Line.rename_number Line.rename_num Line.rename_pair Line.rename_ex Line.rename_and
  from Q5Bounds.Q5.Lower.Frontend.CodeLineTheory
variable {n m d e k : Nat} {Γ : List (HF.Formula n)} {Δ : List (HF.Formula m)}
  {g : Fin n → Fin m} {a u v w t i j x y z o r W N H D A R U T p b c σ τ τ' h j' r' z' u' : Fin n}
  {G : HF.Formula 1} {s : Fin 6 → Fin n} {Λ : List (HF.Formula 0)}
attribute [local irreducible] combined Rest.rest
open Least (someIn)
open Row.MP (sat satMap satDepth)
open Row.MP.Witness.Reach (Base)
open Row.MP.Tag (mapPair mapLit)
open GraphKit (depth_and depth_ex)
open GuardRewrite (Bi)
open private Line.rename_comp from Q5Bounds.Q5.Lower.Frontend.CodeLineTheory
variable {Q : HF.Formula n}

open SetArithmetic (two)

theorem succOfLit (A : Base Γ) (zero : Pf Γ (numeralF z 0) 0)
    (one : Pf Γ (numeralF o 1) 0) : Pf Γ (successor z o) 80000 := by
  rw [numeralF,numeralF] at one
  rw [numeralF] at zero
  refine pad (Row.Unary.Alignment.takeBoth (d:=78000) one
    (of_decide_eq_true rfl) (by rw [AddAdvance.succDepth];decide) ?_) (by decide)
  intro Δ e start next
  have E := (A.map e).facts.data.basis.env
  have eq := E.emptyEq (x:=0) (y:=z.succ) start.arithmetic (carry e zero).arithmetic
  have ag : AddAdvance.Agree Δ (two 0 o.succ) (two z.succ o.succ) 2000 := by
    refine Fin.cases ?_ (Fin.cases ?_ fun i => i.elim0)
    · exact ⟨AddSeed.pad eq (by decide),AddSeed.pad (E.symm eq) (by decide)⟩
    exact ⟨AddSeed.pad (E.refl _) (by decide),AddSeed.pad (E.refl _) (by decide)⟩
  have h := AddAdvance.congrFull E (successor 0 1) (by decide +kernel) _ _ ag (by decide)
  exact (AddSeed.ap h (next.arithmetic (e:=0))).enlarge (by decide) (by decide +kernel)

end Q5Bounds.Frontend.SetProof.Prepared.Comparison.Root.Proof.Scan.Truth
end
