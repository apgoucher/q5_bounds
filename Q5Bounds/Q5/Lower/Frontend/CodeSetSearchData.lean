import Q5Bounds.Q5.Lower.Frontend.CodeSetSearch
import Q5Bounds.Q5.Lower.Frontend.CodeSetLogic

/-! # The order and check name in the return hypotheses -/
noncomputable section
namespace Q5Bounds.Frontend.SetProof.Search
open Q5Bounds.Q5.Lower
open LaverWA0 VonNeumannArithmetic
open CodeInduction.ForcedFinish
open Q5Bounds.Choice.SetForcing
open Superhuge.GroundTransfer
open SetArithmetic (rename three)
open GraphKit (depth depth_and)
open private CodeInduction.Line.rename_comp from Q5Bounds.Q5.Lower.Frontend.CodeLineTheory

private theorem parts {p q t s : HF.Formula 12} {Δ : List (HF.Formula 12)}
    (h : Deriv Δ (andF p (andF q (andF t s))) 0 0)
    (small : depth (andF p (andF q (andF t s))) ≤ 760) :
    Deriv Δ p (2^256) 24 ∧ Deriv Δ q (2^256) 48 ∧ Deriv Δ t (2^256) 72 := by
  have a := h.enlarge (Nat.zero_le (2^256)) le_rfl
  have cap : price (andF p (andF q (andF t s))) ≤ 2^256 :=
    (Nat.add_le_add_left (Nat.mul_le_mul_left 4 small) 24).trans (by decide)
  have b := a.right cap
  have lower : price (andF q (andF t s)) ≤ 2^256 := by
    rw [price,depth_and] at cap
    rw [price]
    omega
  have c := b.right lower
  exact ⟨a.left cap,b.left lower,c.left (by rw [price,depth_and] at lower; rw [price]; omega)⟩

def ordered : HF.Formula 12 := rename (three 1 2 3) Link.orderF
def input : HF.Formula 12 := rename (three 4 11 11) GraphKit.Checks.formula
def forced (u : HF.Formula 3) : HF.Formula 12 :=
  rename (Atomic.five 0 1 2 3 4) (Restricted.test atomic (bothNat u))

private theorem forced_eq : forcedF = forced (matrix MatrixEval.check) := by
  rw [forcedF,CodeInduction.Line.Ground.positive,CodeInduction.Line.Ground.renamedTest,
    CodeInduction.Line.rename_comp]
  unfold forced
  apply congrArg (fun σ => rename σ (Restricted.test atomic (bothNat (matrix MatrixEval.check))))
  funext j
  repeat' first | rfl | exact Fin.elim0 j | refine Fin.cases ?_ ?_ j <;> clear j <;> try intro j

variable (Ω : List (HF.Formula 1))

abbrev context := returning ++ raised Ω

theorem data : Deriv (context Ω) ordered (2^256) 24 ∧
    Deriv (context Ω) input (2^256) 48 ∧ Deriv (context Ω) (.mem 4 3) (2^256) 72 := by
  have h : Deriv (context Ω) Link.dataF 0 0 :=
    .hyp (List.mem_append.mpr (.inl (.tail _ (.tail _ List.mem_cons_self))))
  exact parts h Link.data_depth

theorem valid : Deriv (context Ω) (.mem 0 1) 0 0 :=
  .hyp (List.mem_append.mpr (.inl (.tail _ (.tail _ (.tail _ List.mem_cons_self)))))

theorem numeric : Deriv (context Ω) (number 11) 0 0 :=
  .hyp (List.mem_append.mpr (.inl (.tail _ List.mem_cons_self)))

theorem positive : Deriv (context Ω) (forced (matrix MatrixEval.check)) 0 0 := by
  rw [← forced_eq]
  exact .hyp (List.mem_append.mpr (.inl List.mem_cons_self))

end Q5Bounds.Frontend.SetProof.Search
end
