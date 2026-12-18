import Q5Bounds.Q5.Lower.Frontend.CodeRankSetup
import Q5Bounds.Q5.Lower.Frontend.CodeRankChoose

/-! # Ground facts in the setup sequent of the forced decoder -/
noncomputable section
namespace Q5Bounds.Frontend.Source.Forcing.Realize.Critical.Local.Vacant
open Q5Bounds.Q5 Q5Bounds.Q5.Lower GraphKit
open LaverWA0 YesMetaZFC.Logic YesMetaZFC.Logic.FirstOrder
open CutoffCompactness ScopeCalculus MoveLive
open Uniform (inputScope)
open Proof

open RawAccessibleNames (guard)

open CodeInduction
variable {k h : Nat}

private theorem closeWeak {F : Ctx} (p : HF.Formula 0) :
    (ambient p (Fin.elim0 : Fin 0 → Raw F)).weakenFree Kind.num =
      ambient p (Fin.elim0 : Fin 0 → Raw (.num::F)) := by
  let ρ : VariableRenaming F (.num :: F) := VariableRenaming.weaken Kind.num
  rw [show Formula.weakenFree (σ := language) Kind.num
      (ambient p (Fin.elim0 : Fin 0 → Raw F)) =
    inst (ambient p Fin.elim0) (VariableSubstitution.of_renaming ρ)
    from (Formula.substituteMapped_of_renaming ρ _).symm,substAmbient]
  exact congrArg (ambient p) (funext fun i => i.elim0)

private theorem readSentence (p : HF.Formula 0) :
    Line.read p (Fin.elim0 : Fin 0 → Raw ForcedFinish.base) = ambient p Fin.elim0 := by
  erw [Line.read,ambientPattern,substAmbient]
  exact congrArg (ambient p) (funext fun i => i.elim0)

theorem closedAtSetup {p : HF.Formula 0}
    (d : Deduction context (ambient p Fin.elim0) k h) :
    Deduction ForcedFinish.start (Line.read p Fin.elim0) k (h+10) := by
  have a := inSetup d
  simp only [Telescope.lift,closeWeak] at a
  rw [readSentence]
  exact a

theorem emptyAtSetup :
    Deduction ForcedFinish.start (Line.read emptySet Fin.elim0) 5961 155 :=
  closedAtSetup groundEmpty

end Q5Bounds.Frontend.Source.Forcing.Realize.Critical.Local.Vacant
end
