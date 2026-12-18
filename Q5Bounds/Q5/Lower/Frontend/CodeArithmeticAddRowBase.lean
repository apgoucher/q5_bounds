import Q5Bounds.Q5.Lower.Frontend.CodeArithmeticFirst
import Q5Bounds.Q5.Lower.Frontend.CodeMulAdvance

/-! # Comparing the previous entries and aligning the new keys -/
noncomputable section
namespace Q5Bounds.Frontend.SetProof.Iteration
open Q5Bounds.Q5.Lower
open LaverWA0 VonNeumannArithmetic
open SetArithmetic (rename two)
open GraphKit (depth depth_rename depth_and)
open GroundMatrix.Terms.Addition (cap)
open AddSeed
open Search.Reflection.NumberLaws.Pure (Basis)
open private Search.Reflection.NumberLaws.Pure.succEq
  from Q5Bounds.Q5.Lower.Frontend.CodeSearchFixedPure
variable {n d : Nat} {Γ : List (HF.Formula n)} {g h i j k u v a b c t : Fin n}

theorem atPrevious (prev : Pf Γ (compareAt g h i) 512)
    (a : Pf Γ (entry g i u) 24) (b : Pf Γ (entry h i v) 24) :
    Pf Γ (.eq u v) 518 := by
  have q : Pf Γ ((entry g i u).imp ((entry h i v).imp (.eq u v))) 516 := by
    apply ((prev.allE u).allE v).enlarge _ le_rfl
    simp only [price,depth,depth_rename,entryDepth,K,cap]
    exact of_decide_eq_true rfl
  exact ap (ap q a) b

theorem nextEntry (E : Basis Γ) (s : Pf Γ (successor i j) 0)
    (t : Pf Γ (successor i k) 48) (h : Pf Γ (entry g k v) 72) :
    Pf Γ (entry g j v) 720 := by
  have q : Pf (successor i k :: Γ) (.eq k j) 340 :=
    Search.Reflection.NumberLaws.Pure.succEq (E.push _) (get List.mem_cons_self) (pad (extra _ s) (by decide))
  have e : Pf Γ (.eq k j) 343 :=
    (t.cut q).enlarge (of_decide_eq_true rfl) le_rfl
  exact pad (moveKey E e h) (by decide)

end Q5Bounds.Frontend.SetProof.Iteration
end
