import Q5Bounds.Q5.Lower.Frontend.CodeSiteNumericVariableStack
import Q5Bounds.Q5.Lower.Frontend.CodeSiteNumericVariableTracked
import Q5Bounds.Q5.Lower.Frontend.CodeRowFlagUnit
import Q5Bounds.Q5.Lower.Frontend.CodeSiteNumericTrackOutput

/-! # The source successor and its interpretation as addition by one -/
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

structure SuccCode (Γ : List (HF.Formula n)) (x y z o t a b : Fin n) : Prop where
  zero : Pf Γ (numeralF z 0) 0
  one : Pf Γ (numeralF o 1) 0
  two : Pf Γ (numeralF t 2) 0
  first : Pf Γ (pairF x z a) 0
  second : Pf Γ (pairF o a b) 0
  code : Pf Γ (pairF t b y) 0

theorem SuccCode.map (v : SuccCode Γ x y z o t a b) (e : Force.extend g Γ Δ) :
    SuccCode Δ (g x) (g y) (g z) (g o) (g t) (g a) (g b) :=
  ⟨mapLit e v.zero,mapLit e v.one,mapLit e v.two,mapPair e v.first,
    mapPair e v.second,mapPair e v.code⟩

theorem plusOne (A : Base Γ) (no : Pf Γ (numeralF o 1) 0)
    (nu : Pf Γ (number u) 0) (step : Pf Γ (successor u v) 0) :
    Pf Γ (plus u o v) 8100 := by
  rw [numeralF,numeralF] at no
  refine Row.Unary.Alignment.takeBoth (d:=8000) no (of_decide_eq_true rfl)
    (by have h : depth (plus u o v) = 77 := AddAdvance.graphDepth u o v;omega) ?_
  intro Δ e emptyZ succZ
  rw [Line.rename_plus]
  have n : Pf Δ (numeralF 0 0) 0 := by rw [numeralF];exact emptyZ
  exact Row.Rejection.Flag.addAtOne (A.map e) n (pad succZ (by decide))
    (pad (Row.MP.numMap e nu) (by decide)) (carry e step)

theorem withSuccAt (A : Base Γ) (nu : Pf Γ (number u) 0)
    (sz : depth Q ≤ 2000)
    (go : ∀ {Δ : List (HF.Formula (n+1))}, Force.extend Fin.succ Γ Δ →
      Pf Δ (number 0) 0 → Pf Δ (successor u.succ 0) 0 → Pf Δ (rename Fin.succ Q) d) :
    Pf Γ Q (d+832) := by
  have x := DecoderArithmetic.Values.successorAt (x:=u) A.facts.data
    (nu.arithmetic (e:=512))
  exact pad (Row.Unary.Alignment.takeBoth (d:=d)
    (x.enlarge (show AddSeed.K ≤ Strong.K by decide) le_rfl)
    (of_decide_eq_true rfl) sz go) (by omega)

end Q5Bounds.Frontend.SetProof.Prepared.Comparison.Root.Proof.Scan.Truth
end
