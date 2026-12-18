import Q5Bounds.Q5.Lower.Frontend.CodePositive
import Q5Bounds.Q5.Lower.Frontend.CodeCalibrateReturn

/-! # The three slots of the positive arithmetic matrix after matching -/
noncomputable section
namespace Q5Bounds.Frontend.SetProof.Positive
open Q5Bounds.Q5.Lower
open LaverWA0 YesMetaZFC.Logic FirstOrder
open CutoffCompactness ScopeCalculus MoveLive
open CodeInduction CodeInduction.ForcedFinish
open Source (Deduction)
open Line (read)
open SetArithmetic (three)
open RawAccessibleNames (guard)
open RawEventualHeredity (nameEquality)
open Source.Forcing.Realize.Critical.Local (substAmbient)
open private Line.Gen.wk from Q5Bounds.Q5.Lower.Frontend.CodeLineGen
open private Numeric.shift from Q5Bounds.Q5.Lower.Frontend.CodeAll
open private tokenRank shiftToken from Q5Bounds.Q5.Lower.Frontend.CodePositiveNames

abbrev scope : Ctx := .num :: .num :: rawScope
abbrev rawLimit : Raw scope := .fvar (.there (.there limit))
abbrev rawOutput : Raw scope := .fvar (.there (.there output))
abbrev original : Variable scope Kind.num := .there (.there request)

private theorem shiftThree {F : Ctx} (p : HF.Formula 3) (x y z : Raw F) :
    (read p (three x y z)).weakenFree Kind.num =
      read p (three (x.weakenFree Kind.num) (y.weakenFree Kind.num) (z.weakenFree Kind.num)) := by
  rw [Line.read_ambient,Line.read_ambient,Line.Gen.wk,substAmbient]
  apply congrArg (GraphKit.ambient _)
  rw [← SetArithmetic.three_map (fun a : Raw F => a.weakenFree Kind.num)]
  funext i
  exact Term.substituteMapped_of_renaming (sourceFree := F) (targetFree := Kind.num :: F)
    (VariableRenaming.weaken Kind.num) _

private theorem args : Link.Accept.push (Link.Accept.push input) =
    three (.fvar limit) (.fvar output) (name request) := by
  funext i
  match i with
  | 0 | 1 | 2 => rfl

theorem raw : Deduction matched
    (read matrix (three rawLimit rawOutput (name original))) 0 0 := by
  have h : Deduction matched
      (((read matrix (Link.Accept.push (Link.Accept.push input))).weakenFree Kind.num).weakenFree
        Kind.num) 0 0 := .hyp (.there (.there .here))
  rw [args,shiftThree,shiftThree] at h
  exact h

theorem originalGuard : Deduction matched (guard (name original)) 0 0 := by
  let r : Ref (Link.Accept.step (returned Link.kept) input) (guard (name (.there z))) :=
    .there (.there (Numeric.shift .raw (Calibrate.inputGuard Link.kept)))
  let s : Ref opened (guard (name request)) := .there (.there (.there (Numeric.shift .raw r)))
  let t : Ref (bind opened output) (guard (name (.there request))) :=
    .there (Numeric.shift .num s)
  exact .hyp (.there (Numeric.shift .num t))

theorem rawLimitGuard : Deduction matched (guard rawLimit) 0 0 :=
  .hyp (.there (.there (.there (.there .here))))

theorem rawOutputGuard : Deduction matched (guard rawOutput) 0 0 :=
  .hyp (.there (.there (.there (.there (.there (.there .here))))))

theorem limitRep :
    Deduction matched (guard (name .here)) 32 3 ∧
    Deduction matched (nameEquality rawLimit (name .here)) 32 3 := by
  have h : Deduction matched (token (F:=.num :: rawScope) (.there limit)) 0 0 := .hyp .here
  have r := tokenRank (F:=.num :: rawScope) (.there limit)
  unfold token at h r
  exact ⟨h.left.enlarge (by simp only [formulaRank] at r ⊢; omega) (by decide),
    h.right.enlarge (by simp only [formulaRank] at r ⊢; omega) (by decide)⟩

theorem outputRep :
    Deduction matched (guard (name ReturnCheck.output)) 32 3 ∧
    Deduction matched (nameEquality rawOutput (name ReturnCheck.output)) 32 3 := by
  have h : Deduction matched ((token output).weakenFree Kind.num) 0 0 := .hyp (.there .here)
  have r := tokenRank output
  rw [← Proof.formulaRank_weaken (s:=Kind.num),shiftToken] at r
  rw [shiftToken] at h
  exact ⟨outputGuard opened output limit,
    h.right.enlarge (by simp only [formulaRank] at r ⊢; omega) (by decide)⟩

end Q5Bounds.Frontend.SetProof.Positive
end
