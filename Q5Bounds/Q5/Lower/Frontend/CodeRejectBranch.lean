import Q5Bounds.Q5.Lower.Frontend.CodeRejectMatrix

/-! # The paired input in the two-witness rejection context

Syntactic equality of assumptions means that this substitution costs
no rank or height. The original raw binders and guards stay in scope. -/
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

theorem matrix_read {F : Ctx} (ρ : Fin 3 → Raw F) :
    read Accept.matrix ρ = read Accept.matrix (three (ρ 0) (ρ 2) (ρ 2)) := by
  have r := Line.read_rename Accept.matrix diagonal ρ
  rw [matrix_eq,diagonal,SetArithmetic.three_map] at r
  exact r

def input : Variable Accept.scope Kind.num := GraphKit.after Accept.params .here

def reduced : Assumptions Accept.scope :=
  read Accept.matrix (three top (name input) (name input)) ::
    Accept.step (Accept.step start Accept.v) (Accept.push Accept.v)

theorem branch_eq : Accept.branch = reduced :=
  congrArg (fun p => p :: Accept.step (Accept.step start Accept.v) (Accept.push Accept.v))
    (matrix_read (Accept.push (Accept.push Accept.v)))

theorem reject (h : Deduction reduced Accept.certificate (2^254) (2^254-4)) :
    Deduction Accept.branch Accept.certificate (2^254) (2^254-4) := by
  rw [branch_eq]
  exact h

end Q5Bounds.Frontend.SetProof.Rejection
end
