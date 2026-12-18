import Q5Bounds.Q5.Lower.Frontend.CodeSiteNumericTrackSuccEmission
import Q5Bounds.Q5.Lower.Frontend.CodeSiteNumericTrackSuccTotal
import Q5Bounds.Q5.Lower.Frontend.CodeSiteNumericTrackOutput
import Q5Bounds.Q5.Lower.Frontend.CodeSiteNumericWithChild

/-! # Semantic closure of the numerical scan under successor -/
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

open Row.MP (sat satMap satDepth)
open Row.MP.Witness.Reach (Base)
open Row.MP.Tag (mapPair mapLit)
open GraphKit (depth_and depth_ex)
open GuardRewrite (Bi)
open private Line.rename_comp from Q5Bounds.Q5.Lower.Frontend.CodeLineTheory
variable {Q : HF.Formula n}

open private Least.liveNum from Q5Bounds.Q5.Lower.Frontend.CodeSiteNumericLeastGuardDrop

theorem resultRename {good : HF.Formula 1} (f : Fin n → Fin m) :
    rename f (Least.someIn U (output good H.succ U.succ T.succ D.succ σ.succ N.succ w.succ x.succ 0)) =
    Least.someIn (f U) (output good (f H).succ (f U).succ (f T).succ (f D).succ
      (f σ).succ (f N).succ (f w).succ (f x).succ 0) := by
  simp only [Least.someIn,Line.rename_ex,Line.rename_and,rename,outputMap]
  rfl

attribute [local irreducible] output emission total Least.someIn

theorem succOutput (B : Tag.Supplied Γ G s Λ) (reg : Registered Λ)
    (add : adjoinF ∈ Λ) (paid : Row.Rejection.Term.law ∈ Λ)
    (fixed : Least.Fixed Γ Index.Emit.operator R (s 2) (s 2) (s 2) H)
    (c : SuccCode Γ x y z o t a b) (ny : Pf Γ (number y) 0)
    (child : Pf Γ (Least.someIn (s 2) (output (combined Rest.rest) H.succ (s 2).succ
      (s 4).succ (s 3).succ σ.succ N.succ w.succ x.succ 0)) 5200) :
    Pf Γ (Least.someIn (s 2) (output (combined Rest.rest) H.succ (s 2).succ (s 4).succ
      (s 3).succ σ.succ N.succ w.succ y.succ 0)) (2^238) := by
  have sg : depth (combined Rest.rest) ≤ 1000 := Prefix.sizeGood.trans (by decide)
  have sm : depth (Least.someIn (s 2) (output (combined Rest.rest) H.succ (s 2).succ (s 4).succ
      (s 3).succ σ.succ N.succ w.succ y.succ 0)) ≤ 2000 := by
    rw [someDepth (s 2)]
    exact (Nat.add_le_add_right (outputSize sg ..) 6).trans (by decide)
  refine pad (withChild (H:=H) (U:=s 2) (T:=s 4) (D:=s 3) (d:=2^237+12000) sg child sm ?_) (by decide)
  intro m Δ g e u lu nu totalU emitU
  refine pad (withSuccAt (d:=2^237+11000) (B.map e).basis nu (by rwa [depth_rename]) ?_) (by decide)
  intro Θ f nv step
  have i := Force.comp e f
  have C := B.map i
  have tt := carry f totalU
  have ee := carry f emitU
  rw [totalMap] at tt
  rw [emissionMap] at ee
  have totalV := succTotal C reg add (c.map i) (Row.MP.numMap i ny) (Row.MP.numMap f nu) nv step tt
  have emitV := succEmission C add paid (fixed.map i) (c.map i) ee (carry f lu) step
  rw [resultRename,resultRename]
  exact pad (makeOutput sg (Least.liveNum C.ground nv) nv totalV emitV) (by decide)

end Q5Bounds.Frontend.SetProof.Prepared.Comparison.Root.Proof.Scan.Truth
end

