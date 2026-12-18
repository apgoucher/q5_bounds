import Q5Bounds.Q5.Lower.Frontend.CodePermutationCondition
import Q5Bounds.Q5.Lower.Frontend.CodeJointReverseRows

/-! # Single-valuedness and reversal of a matched condition member

A global graph law supplies its local version at an arbitrary member.
Iterating under one fresh membership hypothesis at a time costs thirty
steps per layer and gives the four levels required by the row comparison.
-/
noncomputable section
namespace Q5Bounds.Frontend.SetProof.Greatest.Permutation.Carrier
open Q5Bounds.Q5.Lower
open LaverWA0 VonNeumannArithmetic
open Force (Pf K carry pad)
open GraphKit (depth)
open Q5Bounds.Frontend.SetProof.Order (EqEnv)

variable {n : Nat} {Γ : List (HF.Formula n)} {F S x y z : Fin n}

private theorem functionalLayer (i : Nat) (u : i ≤ 4) (h : Pf Γ (functional F) 0)
    (x : Fin n) : Pf Γ (layer i F x) (2 + 30*i) := by
  induction i generalizing n with
  | zero => exact (h.allE x).enlarge (of_decide_eq_true rfl) le_rfl
  | succ i ih =>
    have here : Pf Γ (uniqueAt F x) 2 :=
      (h.allE x).enlarge (of_decide_eq_true rfl) le_rfl
    have j := Order.added (.mem 0 x.succ) Γ
    have c := ih (F:=F.succ) (by omega) (carry j h) 0
    have old : Pf Γ (before i F x) (2 + 30*i + 6) := by
      apply c.impI.allI.enlarge _ le_rfl
      simp only [price,depth,depLayer,K]; omega
    have r : price (layer (i+1) F x) ≤ K := by
      rw [price,depLayer]; unfold K; omega
    rw [layer] at r ⊢
    exact pad (here.andI old r) (by omega)

private theorem reverseLayer (i : Nat) (u : i ≤ 4) (h : Pf Γ (Reverse.symmetric F) 0)
    (x : Fin n) : Pf Γ (Reverse.layer i F x) (2 + 30*i) := by
  induction i generalizing n with
  | zero => exact (h.allE x).enlarge (of_decide_eq_true rfl) le_rfl
  | succ i ih =>
    have here : Pf Γ (Reverse.reverseAt F x) 2 :=
      (h.allE x).enlarge (of_decide_eq_true rfl) le_rfl
    have j := Order.added (.mem 0 x.succ) Γ
    have c := ih (F:=F.succ) (by omega) (carry j h) 0
    have old : Pf Γ (Reverse.before i F x) (2 + 30*i + 6) := by
      apply c.impI.allI.enlarge _ le_rfl
      simp only [price,depth,Reverse.depLayer,K]; omega
    have r : price (Reverse.layer (i+1) F x) ≤ K := by
      rw [price,Reverse.depLayer]; unfold K; omega
    rw [Reverse.layer] at r ⊢
    exact pad (here.andI old r) (by omega)

theorem same (E : EqEnv Γ) (ext : Ext Γ) (s : Swaps Γ S)
    (func : Pf Γ (functional F) 0) (l : Pf Γ (member .condition F S x y) 24)
    (r : Pf Γ (member .condition F S x z) 24) : Pf Γ (.eq y z) (2^210) := by
  have h := functionalLayer 4 (by decide) func x
  exact pad (conditionDeterminate (G:=F) E ext s.determines (selfExtension Γ)
    x y z (pad h (by decide)) l r) (by decide)

theorem reverse (s : Swaps Γ S) (back : Pf Γ (Reverse.symmetric F) 0)
    (l : Pf Γ (member .condition F S x y) 24) :
    Pf Γ (member .condition F S y x) (2^210) := by
  have h := reverseLayer 4 (by decide) back x
  exact pad (Reverse.conditionCase (G:=F) s (selfExtension Γ) x y
    (pad h (by decide)) l) (by decide)

end Q5Bounds.Frontend.SetProof.Greatest.Permutation.Carrier
end
