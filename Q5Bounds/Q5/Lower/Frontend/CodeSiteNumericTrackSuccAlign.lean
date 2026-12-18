import Q5Bounds.Q5.Lower.Frontend.CodeSiteNumericTrackSuccBase
import Q5Bounds.Q5.Lower.Frontend.CodeSiteNumericPurePush

/-! # Alignment for the emitted target slot -/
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
open Least (someIn)
open Row.MP (sat satMap satDepth)
open Row.MP.Witness.Reach (Base)
open Row.MP.Tag (mapPair mapLit)
open GraphKit (depth_and depth_ex)
open GuardRewrite (Bi)
open private Line.rename_comp from Q5Bounds.Q5.Lower.Frontend.CodeLineTheory
variable {Q : HF.Formula n}

open Source.Forcing.Decoder (four)
open MatrixEval (E)
variable {η : Nat → Fin n}

theorem retarget (A : Base Γ) (l : Pf Γ (.eq z j) (2^230))
    (v : Pf Γ (variableValue U T τ z y) 0) :
    Pf Γ (variableValue U T τ j y) (2^234) := by
  let f : Fin 5 → Fin n := Fin.cases U (four T τ z y)
  let g : Fin 5 → Fin n := Fin.cases U (four T τ j y)
  have r (x : Fin n) := Order.AtRank.refl (k:=K) (by decide) A.eq x
  have a : Order.AtRank.Agree K Γ f g (2^230+8) := by
    refine Fin.cases ?_ (Fin.cases ?_ (Fin.cases ?_ (Fin.cases ?_ (Fin.cases ?_ fun i => i.elim0))))
    · exact ⟨pad (r U) (by decide),pad (r U) (by decide)⟩
    · exact ⟨pad (r T) (by decide),pad (r T) (by decide)⟩
    · exact ⟨pad (r τ) (by decide),pad (r τ) (by decide)⟩
    · exact ⟨pad l (by decide),pad (Order.AtRank.symm (by decide) A.eq l) (by decide)⟩
    · exact ⟨pad (r y) (by decide),pad (r y) (by decide)⟩
  have p := Order.AtRank.congr A.eq (variableValue 0 1 2 3 4)
    (by rw [valueSize];decide) _ _ a (by decide)
  rw [valueMap,valueMap,valueSize] at p
  exact pad (ap p v) (by decide)

theorem alignedTarget (A : Base Γ) (target : Pf Γ (.eq (η 20) z) (2^229))
    (v : Pf Γ (variableValue U T τ z y) 0) :
    Aligned Γ U T τ η (fun _ : Fin 1 => E.var 20) (fun _ => y) (2^234) := by
  intro m Δ f e _ j arg
  have eq : Pf Δ (.eq (f (η 20)) j) 0 := arg.val
  have l := Order.AtRank.symm (by decide) (A.map e).eq (carry e target)
  have w := carry e v
  rw [valueMap] at w
  exact retarget (A.map e) (pad (Order.AtRank.trans (by decide) (A.map e).eq l eq)
    (by decide)) w

theorem alignedChild (B : Tag.Supplied Γ G s Λ) (add : adjoinF ∈ Λ)
    (live : Pf Γ (.mem τ (s 2)) 0) (arg : Pf Γ (.mem x (s 2)) 0)
    (ord : Pf Γ (ordered x τ τ') 0) (fresh : Pf Γ (.mem τ' (s 2)) 0)
    (target : Pf Γ (.eq (η 20) z) (2^229))
    (v : Pf Γ (variableValue (s 2) (s 4) τ z y) 0) :
    Aligned Γ (s 2) (s 4) τ' η
      (SetArithmetic.two (.lit 0) (MatrixEval.Table.plus (.var 20) (.lit 1)))
      (SetArithmetic.two x y) (2^234+40000) := by
  exact Aligned.raise (Aligned.push (alignedTarget B.basis target v) B add live arg ord fresh) (by decide)

end Q5Bounds.Frontend.SetProof.Prepared.Comparison.Root.Proof.Scan.Truth
end
