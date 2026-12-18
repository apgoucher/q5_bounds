import Q5Bounds.Q5.Lower.Frontend.RealizeTests

/-! # Cost of the tagged forcing tests -/
noncomputable section
namespace Q5Bounds.Frontend.Source.Forcing.Realize
open LaverWA0 VonNeumannArithmetic
open Q5Bounds.Choice.SetForcing
open Q5Bounds.Q5.Lower GraphKit
open Q5Bounds.DoughertyJech.Embeddings.Relations

private theorem branch_depth {P Q : Test4} {n : Nat}
    (room : 40 ≤ n) (left : depth P ≤ n) (right : depth Q ≤ n) :
    depth (branch P Q) ≤ n + 14 := by
  have a : depth (ordered 1 0 2 : HF.Formula 6) ≤ 40 := by decide +kernel
  have b : depth (empty 1 : HF.Formula 6) ≤ 40 := by decide +kernel
  have dis (φ ψ : HF.Formula 6) : depth (orF φ ψ) = max (depth φ + 1) (depth ψ) + 1 := by
    change max (max (depth φ) 0 + 1) (depth ψ) + 1 = _
    rw [Nat.max_zero]
  simp only [branch,depth_ex,depth_and,depth_rename,dis,depth,Nat.max_zero]
  have u := max_le ((b.trans room).trans (Nat.le_succ n)) (Nat.succ_le_succ left)
  have v := max_le (Nat.succ_le_succ (b.trans room)) (Nat.succ_le_succ right)
  omega

private theorem op_depth (i : Basic) : depth (op i) ≤ 50 := by
  cases i <;> decide +kernel

private theorem operations_depth : depth operations ≤ 470 := by
  have u (i j) := branch_depth (by decide) (op_depth i) (op_depth j)
  have v (i j k l) := branch_depth (by decide) (u i j) (u k l)
  exact (branch_depth (by decide) (v .bot .imp .eq .mem) (v .all .first .lift .const)).trans
    (by decide)

private theorem spec_depth (φ : HF.Formula 5) :
    depth (Table.specF φ) = max 30 (depth φ) + 10 := by
  have code : depth (Table.hasF 3 2 1 0 : HF.Formula 7) = 30 := by decide +kernel
  simp only [Table.specF,Superhuge.both,depth,depth_and,depth_rename,code,Nat.zero_max]
  omega

private theorem tables_depth : depth tables ≤ 470 := by
  have a : depth (closedF 0 : Test4) ≤ 430 := by decide +kernel
  have b : depth checkTest ≤ 430 := by rw [checkTest,depth_rename]; exact Checks.small
  have c : depth (Table.specF atomic.equal) ≤ 430 := by rw [spec_depth]; decide +kernel
  have d : depth (Table.specF atomic.member) ≤ 430 := by rw [spec_depth]; decide +kernel
  exact (branch_depth (by decide) (branch_depth (by decide) c d)
    (branch_depth (by decide) a b)).trans (by decide)

private theorem bound_depth : depth bound ≤ 470 := by
  simp only [bound,depth_ex,depth_and,depth_rename,depth]
  decide +kernel

theorem peak : tests.peak ≤ 470 := by
  have d : depth (subF 0 1 : HF.Formula 2) ≤ 470 := by decide
  have c : depth (ordered 0 1 2 : HF.Formula 3) ≤ 470 := by decide +kernel
  exact max_le (max_le (NameTests.names_depth.trans (by decide)) bound_depth)
    (max_le (max_le d c) (max_le operations_depth tables_depth))

theorem fits : Fixed.Fits tests.clauses 470 := tests.fit (by decide) peak

end Q5Bounds.Frontend.Source.Forcing.Realize
