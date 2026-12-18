import Q5Bounds.Q5.Lower.Frontend.CodeReadout
import Q5Bounds.Q5.Lower.Frontend.CodeGuardOutput

/-! # Returning a numerical search result without decoding its table

The checked arithmetic formula has three numerical slots, for the
limit, output and request. Only the output must be in the hereditary
cut. The proof is independent of any particular factorisation of
the request into matrix and proof codes.
-/
noncomputable section
namespace Q5Bounds.Frontend.CodeInduction.ReturnCheck
open Q5Bounds.Q5.Lower
open LaverWA0 YesMetaZFC.Logic YesMetaZFC.Logic.FirstOrder
open CutoffCompactness ScopeCalculus MoveLive
open Source (Deduction)
open Source.Forcing.Realize.Critical
open Uniform (inputScope)
open private Answer.bound from Q5Bounds.Q5.Lower.Frontend.CodeGuardOutput

variable {F : Ctx} {Γ : Assumptions F} {k d : Nat}

abbrev choices : Ctx := [.num,.num]
abbrev output : Variable (choices ++ F) Kind.num := .there .here

/-- The literal arithmetic check in the open environment. -/
def test (z : Variable F Kind.num) : Form (choices ++ F) :=
  CodeReadout.plug (Uniform.table MatrixEval.check)
    (CodeReadout.args top (number output) (number (GraphKit.after choices z)))

def guarded (z : Variable F Kind.num) : Form F :=
  Telescope.witnesses F choices ((RawAccessibleNames.guard (name output)).conj (test z))

theorem test_rank (z : Variable F Kind.num) : formulaRank (test z) ≤ 28 := by
  rw [test,CodeReadout.rank_plug]
  exact Uniform.check_rank

theorem guarded_rank (z : Variable F Kind.num) : formulaRank (guarded z) ≤ 28 :=
  Answer.bound choices _ (max_le (by change 11 ≤ 28; decide) (test_rank z))

theorem applyOutput (B : Ctx) {Δ : Assumptions (B ++ inputScope)}
    (room : 32 ≤ k)
    (producer : Deduction Δ (guarded (GraphKit.after B .here)) k d) :
    Deduction Δ (Telescope.lift conclusion B) (k+4) (max d 4+6) := by
  let z : Variable (B ++ inputScope) Kind.num := GraphKit.after B .here
  let p := (RawAccessibleNames.guard (name (F:=choices ++ (B ++ inputScope)) output)).conj (test z)
  let Θ := p :: Telescope.extend Δ choices
  have h : formulaRank p ≤ 28 := max_le (by change 11 ≤ 28; decide) (test_rank z)
  have q : formulaRank (Telescope.lift conclusion B) + 1 ≤ k := by
    rw [Telescope.rank_lift]
    have := Answer.answer_rank
    omega
  apply Telescope.consume _ q choices p (h.trans (by omega)) (producer.enlarge le_rfl (le_max_left ..))
  let ρ : Actual inputScope (B ++ inputScope) := VariableSubstitution.of_renaming (GraphKit.after B)
  let σ : Actual inputScope (choices ++ (B ++ inputScope)) :=
    fun i => .fvar (GraphKit.after choices (GraphKit.after B i))
  rw [Answer.afterLift B, Answer.afterLift choices]
  change Deduction Θ ((inst conclusion ρ).substituteFree _) _ _
  rw [inst_subst]
  have a : Deduction Θ p 0 0 := .hyp .here
  have g := test_rank z
  have u := CodeReadout.direct (Γ:=Θ) (k:=32) (d:=1) σ (number output) top
    (a.left.enlarge (by simp only [formulaRank,rank_guard]; omega) le_rfl)
    (a.right.enlarge (by simp only [formulaRank,rank_guard]; omega) le_rfl)
  exact u.enlarge room (le_max_right ..)

end Q5Bounds.Frontend.CodeInduction.ReturnCheck
end
