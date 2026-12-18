import Q5Bounds.Q5.Lower.Frontend.CodeSearchTypeStep

/-! # The built-in output guard of a binary graph -/
noncomputable section
namespace Q5Bounds.Frontend.SetProof.Search.Reflection.NumberLaws
open Q5Bounds.Q5.Lower
open LaverWA0 VonNeumannArithmetic
open Force
variable {n : Nat} {Γ : List (HF.Formula n)} {w : Site n} {p : Fin n}
open CodeInduction
open GraphKit (depth depth_rename depth_and depth_ex)
open SetArithmetic (rename two three)
open private Line.rename_comp Line.rename_and Line.rename_ex from Q5Bounds.Q5.Lower.Frontend.CodeLineTheory
variable {m r d : Nat} {Δ : List (HF.Formula m)}

open private Line.rename_number from Q5Bounds.Q5.Lower.Frontend.CodeLineTheory

def bundle (p q tail : HF.Formula (r+3)) : HF.Formula (r+1) :=
  ex (ex (andF p (andF q (andF (number 1) (andF (number 0) (andF (number 2) tail))))))

private theorem inside {a b u : HF.Formula n} {e : Nat}
    (k : Deriv Γ (andF a b) rank d) (h : depth (andF a b) ≤ T)
    (next : depth b ≤ T → Deriv Γ b rank (d+24) → Deriv Γ u rank e) :
    Deriv Γ u rank e := by
  have priceCap : price (andF a b) ≤ rank := by unfold price rank cap; omega
  exact next (by rw [depth_and] at h; omega) (k.right priceCap)

theorem binaryStep {p q tail : HF.Formula (r+3)} (h : depth (bundle p q tail) ≤ T) :
    Step r zero (returns (bundle p q tail)) := by
  let u := andF p (andF q (andF (number 1) (andF (number 0) (andF (number 2) tail))))
  let Θ : List (HF.Formula r) := [Order.closed r zero]
  let Ξ := ex (ex u) :: Θ.map (rename Fin.succ)
  let Λ := ex u :: Ξ.map (rename Fin.succ)
  let Ψ := u :: Λ.map (rename Fin.succ)
  change depth (ex (ex u)) ≤ T at h
  have hs := retSize h
  rw [depth_ex,depth_ex] at h
  have a : Deriv Ψ u rank 0 :=
    (Deriv.hyp List.mem_cons_self).enlarge (Nat.zero_le _) le_rfl
  have v : Deriv Ψ (number 2) rank 120 := by
    refine inside a (by change depth u ≤ T; omega) fun h₁ b => inside b h₁ fun h₂ c =>
      inside c h₂ fun h₃ d => inside d h₃ fun h₄ e => ?_
    exact e.left (by unfold price rank cap; omega)
  have b : Deriv Λ (ex u) rank 0 :=
    (Deriv.hyp List.mem_cons_self).enlarge (Nat.zero_le _) le_rfl
  have a₁ : Deriv Ξ (ex (ex u)) rank 0 :=
    (Deriv.hyp List.mem_cons_self).enlarge (Nat.zero_le _) le_rfl
  have c := b.exE (q:=number 1) (e:=120) (by rw [Line.rename_number]; exact v) (by rw [price,depth_ex]; unfold rank cap; omega)
    (of_decide_eq_true rfl)
  have l := a₁.exE (q:=number 0) (e:=168) (by rw [Line.rename_number]; exact c) (by rw [price,depth_ex,depth_ex]; unfold rank cap; omega)
    (of_decide_eq_true rfl)
  refine (l.impI.allI (Δ:=Θ)).enlarge ?_ (by decide)
  simp only [returns,depth] at hs
  simp only [price,depth,rank,cap]
  omega

end Q5Bounds.Frontend.SetProof.Search.Reflection.NumberLaws
end
