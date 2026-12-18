import Q5Bounds.Q5.Lower.Frontend.CodeSetSearch
import Q5Bounds.Q5.Lower.Frontend.CodeSetLogic

/-! # Mapping a two-witness numerical search through a pointwise law -/
namespace Q5Bounds.Frontend.SetProof.Search
open Q5Bounds.Q5.Lower
open LaverWA0 VonNeumannArithmetic
open SetArithmetic (rename)
open GraphKit (depth depth_and depth_ex)

variable {n k d : Nat} {Δ : List (HF.Formula n)}

private theorem push {p : HF.Formula n} (a : Deriv Δ p k d) (q : HF.Formula n) :
    Deriv (q :: Δ) p k d :=
  a.weaken fun _ h => List.mem_cons_of_mem _ h

private theorem useHead (p : HF.Formula n) (Δ : List (HF.Formula n)) (k d : Nat) :
    Deriv (p :: Δ) p k d :=
  (Deriv.hyp List.mem_cons_self).enlarge (Nat.zero_le _) (Nat.zero_le _)

private theorem mapSome {p q : HF.Formula (n+1)}
    (rule : Deriv Δ (.all (.imp (number 0) (.imp p q))) k d)
    (src : Deriv Δ (someNat p) k d)
    (a : price (someNat p) + 64 ≤ k) (b : price (someNat q) + 64 ≤ k) :
    Deriv Δ (someNat q) k (d+128) := by
  let t := andF (number 0) p
  let Θ := Δ.map (rename Fin.succ)
  have h := useHead t Θ k 0
  have num := h.left (by simp only [price,someNat,depth_ex] at a ⊢; omega)
  have val := h.right (by simp only [price,someNat,depth_ex] at a ⊢; omega)
  have law := push rule.fresh t
  have out : Deriv (t :: Θ) q k (d+28) := by
    apply ((law.mp num).mp val).enlarge
    · simp only [price,someNat,depth_ex,depth_and,depth] at a b ⊢
      omega
    · omega
  have body := num.andI out (by simp only [price,someNat,depth_ex] at b ⊢; omega)
  have go := body.exFresh (by exact le_trans (Nat.le_add_right _ 64) b)
  exact (src.exE (q := someNat q) go a b).enlarge le_rfl (by omega)

/-- Open both numerical witnesses, apply the matrix implication to the
fresh values, and introduce the same values in the resulting search. -/
theorem mapBoth {p q : HF.Formula (n+2)}
    (rule : Deriv Δ (pointwise p q) k d) (src : Deriv Δ (bothNat p) k d)
    (a : price (bothNat p) + 128 ≤ k) (b : price (bothNat q) + 128 ≤ k) :
    Deriv Δ (bothNat q) k (d+267) := by
  let t := number (0 : Fin (n+1))
  let Θ := Δ.map (rename Fin.succ)
  have law : Deriv (t :: Θ) (.all (.imp (number 0) (.imp p q))) k (d+3) := by
    unfold pointwise at rule
    apply ((push rule.fresh t).mp (useHead t Θ k 0)).enlarge
    · simp only [price,bothNat,someNat,depth_ex,depth_and,depth] at a b ⊢
      omega
    · omega
  have x : price (someNat p) + 64 ≤ k := by
    simp only [price,bothNat,someNat,depth_ex,depth_and] at a ⊢
    omega
  have y : price (someNat q) + 64 ≤ k := by
    simp only [price,bothNat,someNat,depth_ex,depth_and] at b ⊢
    omega
  have inner := mapSome (push law (someNat p)) (useHead _ _ k (d+3)) x y
  have outer : Deriv Δ (.all (.imp t (.imp (someNat p) (someNat q)))) k (d+139) := by
    apply (inner.impI.impI.allI (Δ := Δ)).enlarge
    · simp only [price,bothNat,someNat,depth_ex,depth_and,depth,t] at a b ⊢
      omega
    · omega
  exact mapSome outer (src.enlarge le_rfl (by omega)) (by unfold bothNat at a; omega)
    (by unfold bothNat at b; omega)

end Q5Bounds.Frontend.SetProof.Search
