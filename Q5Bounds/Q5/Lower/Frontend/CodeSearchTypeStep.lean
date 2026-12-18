import Q5Bounds.Q5.Lower.Frontend.CodeSearchNumberLaws
import Q5Bounds.Q5.Lower.Frontend.CodeSearchTyped

/-! # Bounded set proofs of the type of a term

The previous result is a hypothesis at a successor. Discharging it
before translation makes the cost of passing it to this proof independent
of the subterm. The two binary operations need no induction hypothesis. -/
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

def returns (G : HF.Formula (r+1)) : HF.Formula r :=
  .all (G.imp (number 0))

def unary (G : HF.Formula (r+1)) : HF.Formula (r+1) :=
  ex (andF (rename (Fin.cases 0 (Fin.succ ∘ Fin.succ)) G) (successor 0 1))

abbrev cap := T + 1024
abbrev rank := 4*cap
abbrev Step (r : Nat) (law : HF.Formula 0) (u : HF.Formula r) :=
  Deriv [Order.closed r law] u rank 256

theorem retSize {G : HF.Formula (r+1)} (h : depth G ≤ T) :
    depth (returns G) ≤ T+2 := by
  have a : depth (number (0 : Fin (r+1))) ≤ T := of_decide_eq_true rfl
  simp only [returns,depth]; omega

theorem param (i : Fin r) :
    Step r equal ((number i).imp (returns (.eq 0 i.succ))) := by
  have h : Deriv [Order.closed r equal] (.all
      ((number 0).imp (returns (.eq 0 (1 : Fin (r+2)))))) 0 0 :=
    Deriv.hyp List.mem_cons_self
  exact (h.allE i).enlarge (of_decide_eq_true rfl) (by decide)

theorem base (r : Nat) : Step r zero (returns (empty 0)) :=
  (Deriv.hyp List.mem_cons_self).enlarge (Nat.zero_le _) (Nat.zero_le _)

private theorem apSmall {a b : HF.Formula n} {e : Nat}
    (f : Deriv Γ (a.imp b) rank d) (x : Deriv Γ a rank e) :
    Deriv Γ b rank (max d e+1) := (f.mp x).enlarge (max_le le_rfl le_rfl) le_rfl

theorem unaryStep {G : HF.Formula (r+1)} (h : depth (unary G) ≤ T) :
    Step r succ ((returns G).imp (returns (unary G))) := by
  let b := andF (rename (Fin.cases 0 (Fin.succ ∘ Fin.succ)) G)
    (successor (0 : Fin (r+2)) 1)
  have a : depth b ≤ T := by change depth (ex b) ≤ T at h; rw [depth_ex] at h; omega
  have g : depth G ≤ T := by unfold b at a; rw [depth_and,depth_rename] at a; omega
  let Θ := returns G :: [Order.closed r succ]
  let Ξ := ex b :: Θ.map (rename Fin.succ)
  let Λ := b :: Ξ.map (rename Fin.succ)
  have i : Deriv Λ b rank 0 :=
    (Deriv.hyp List.mem_cons_self).enlarge (Nat.zero_le _) le_rfl
  have j : Deriv Ξ (rename Fin.succ (returns G)) 0 0 :=
    Deriv.hyp (.tail _ List.mem_cons_self)
  have l : Deriv Θ (.all (.all ((number 0).imp
      ((successor 0 1).imp (number (1 : Fin (r+2))))))) 0 0 :=
    Deriv.hyp (.tail _ List.mem_cons_self)
  have z := l.fresh
  have w := (z.weaken (Θ:=Ξ) (fun _ i => .tail _ i)).fresh
  have step : Deriv Λ ((number 0).imp ((successor 0 1).imp (number 1))) rank 4 :=
    (w.weaken (fun _ u => .tail _ u)).enlarge (of_decide_eq_true rfl) le_rfl
  have bound : price b ≤ rank := by unfold price rank cap; omega
  have u : price (rename Fin.succ (returns G)) ≤ rank := by
    rw [price,depth_rename]; have := retSize g; unfold rank cap; omega
  rw [returns,rename,rename] at j u
  have ih := (j.fresh.weaken (Θ:=Λ) (fun _ v => .tail _ v)).enlarge
    (max_le (Nat.zero_le _) u) le_rfl
  have done₀ := apSmall ih (i.left bound)
  have out := apSmall (apSmall step done₀) (i.right bound)
  have v : Deriv Ξ (ex b) rank 0 :=
    (Deriv.hyp List.mem_cons_self).enlarge (Nat.zero_le _) le_rfl
  have room : price (ex b)+64 ≤ rank := by rw [price,depth_ex]; unfold rank cap; omega
  have raw := v.exE (q:=number 0) (e:=27)
    (by rw [Line.rename_number]; exact out) room (of_decide_eq_true rfl)
  refine (raw.impI.allI (Δ:=Θ)).impI.enlarge ?_ (by decide)
  have c := retSize h
  have y := retSize g
  change depth (returns (ex b)) ≤ _ at c
  simp only [returns,depth] at c y
  simp only [price,returns,depth,rank,cap]; omega

end Q5Bounds.Frontend.SetProof.Search.Reflection.NumberLaws
end
