import Q5Bounds.Q5.Lower.Frontend.CodeRejectLimit
import Q5Bounds.Q5.Lower.Frontend.CodePositiveCover

/-! # Rejection calibration from the conversion at one numerical limit -/
noncomputable section
namespace Q5Bounds.Frontend.SetProof.Rejection
open Q5Bounds.Q5.Lower
open LaverWA0 YesMetaZFC.Logic FirstOrder
open CutoffCompactness ScopeCalculus MoveLive
open CodeInduction CodeInduction.ForcedFinish CodeInduction.ForcedFinish.Link
open Source.Forcing.Realize.Critical
open Source (Deduction)
open Line (read)
open SetArithmetic (three)

open RawAccessibleNames (guard)
open RawEventualHeredity (nameEquality)
open Source.Forcing.Realize.Critical.Local (substAmbient)
open private Line.Gen.wk from Q5Bounds.Q5.Lower.Frontend.CodeLineGen
open private Numeric.shift from Q5Bounds.Q5.Lower.Frontend.CodeAll
open private Positive.tokenRank from Q5Bounds.Q5.Lower.Frontend.CodePositiveNames

abbrev scope : Ctx := .num :: Accept.scope
abbrev limit : Raw scope := .fvar (.there .here)
abbrev original : Variable scope Kind.num := .there input

private theorem shiftRead {F : Ctx} {n : Nat} (p : HF.Formula n) (ρ : Fin n → Raw F) :
    (read p ρ).weakenFree Kind.num =
      read p ((fun x : Raw F => x.weakenFree Kind.num) ∘ ρ) := by
  rw [Line.read_ambient,Line.read_ambient,Line.Gen.wk,substAmbient]
  apply congrArg (GraphKit.ambient _)
  funext i
  exact Term.substituteMapped_of_renaming (sourceFree := F) (targetFree := Kind.num :: F)
    (VariableRenaming.weaken Kind.num) (ρ i)

theorem raw : Deduction opened
    (read Accept.matrix (three limit (name original) (name original))) 0 0 := by
  have h : Deduction opened
      ((read Accept.matrix (three top (name input) (name input))).weakenFree Kind.num) 0 0 :=
    .hyp (.there .here)
  rw [shiftRead,SetArithmetic.three_map] at h
  exact h

theorem originalGuard : Deduction opened (guard (name original)) 0 0 := by
  let r : Ref (Accept.step start Accept.v) (guard (name (.there Accept.input))) :=
    .there (.there (Numeric.shift .raw Accept.valid))
  let s : Ref reduced (guard (name input)) := .there (.there (.there (Numeric.shift .raw r)))
  exact .hyp (.there (Numeric.shift .num s))

theorem limitGuard : Deduction opened (guard limit) 0 0 := .hyp (.there (.there (.there .here)))

theorem representative :
    Deduction opened (guard (name .here)) 32 3 ∧
    Deduction opened (nameEquality limit (name .here)) 32 3 := by
  have h : Deduction opened (Positive.token (F:=Accept.scope) .here) 0 0 := .hyp .here
  have r := Positive.tokenRank (F:=Accept.scope) .here
  unfold Positive.token at h r
  exact ⟨h.left.enlarge (by simp only [formulaRank] at r ⊢; omega) (by decide),
    h.right.enlarge (by simp only [formulaRank] at r ⊢; omega) (by decide)⟩

theorem ofCoverage (h : Deduction start (Positive.coverage base) (2^253) (2^253))
    (test : Deduction opened query (2^254) (2^254-10)) :
    Deduction Accept.branch Accept.certificate (2^254) (2^254-4) :=
  assemble (Positive.rejectLimit h) test

end Q5Bounds.Frontend.SetProof.Rejection
end
