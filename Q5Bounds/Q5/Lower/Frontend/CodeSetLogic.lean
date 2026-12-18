import Q5Bounds.Q5.Lower.Frontend.CodeSetBlock

/-! # Conjunction and existential rules in the pure set calculus

The conjunction has enough depth to pay for double negation of either
component. Existential elimination introduces one fresh slot and lifts
the refutation of the conclusion into that slot.
-/
namespace Q5Bounds.Frontend.SetProof
open Q5Bounds.Q5.Lower
open LaverWA0
open SetArithmetic (rename)
open VonNeumannArithmetic (andF ex)
open GraphKit (depth depth_and depth_ex)

variable {n k d e : Nat} {Δ : List (HF.Formula n)} {p q : HF.Formula n}

private theorem pushHyp (a : Deriv Δ p k d) (u : HF.Formula n) :
    Deriv (u :: Δ) p k d :=
  a.weaken fun _ h => List.mem_cons_of_mem _ h

private theorem project {u : HF.Formula n} (f : Deriv Δ (andF p q) k d)
    (room : price (andF p q) ≤ k) (small : depth u + 2 ≤ depth (andF p q))
    (bad : Deriv (q :: p :: u.imp .bot :: Δ) .bot 0 1) :
    Deriv Δ u k (d+24) := by
  have a := (pushHyp f (u.imp .bot)).mp bad.impI.impI
  apply a.impI.classical.enlarge
  · simp only [price,depth_and,depth,Nat.max_zero] at room small ⊢
    omega
  · omega

theorem Deriv.left (f : Deriv Δ (andF p q) k d) (room : price (andF p q) ≤ k) :
    Deriv Δ p k (d+24) := by
  apply project f room (by rw [depth_and]; omega)
  have h : Deriv (q :: p :: p.imp .bot :: Δ) (p.imp .bot) 0 0 := .hyp (by simp)
  exact h.mp (.hyp (by simp))

theorem Deriv.right (f : Deriv Δ (andF p q) k d) (room : price (andF p q) ≤ k) :
    Deriv Δ q k (d+24) := by
  apply project f room (by rw [depth_and]; omega)
  have h : Deriv (q :: p :: q.imp .bot :: Δ) (q.imp .bot) 0 0 := .hyp (by simp)
  exact h.mp (.hyp (by simp))

theorem Deriv.andI (a : Deriv Δ p k d) (b : Deriv Δ q k e)
    (room : price (andF p q) ≤ k) : Deriv Δ (andF p q) k (max d e + 24) := by
  let refute := p.imp (q.imp .bot)
  have h : Deriv (refute :: Δ) refute 0 0 := .hyp List.mem_cons_self
  apply ((h.mp (pushHyp a refute)).mp (pushHyp b refute)).impI.enlarge
  · exact max_le (max_le (max_le (Nat.zero_le _) le_rfl) le_rfl) room
  · omega

theorem Deriv.exI {p : HF.Formula (n+1)} (i : Fin n)
    (a : Deriv Δ (rename (atSlot i) p) k d) (room : price (ex p) ≤ k) :
    Deriv Δ (ex p) k (d+12) := by
  let forbid := HF.Formula.all (p.imp .bot)
  have h : Deriv (forbid :: Δ) forbid 0 0 := .hyp List.mem_cons_self
  have no : Deriv (forbid :: Δ) ((rename (atSlot i) p).imp .bot)
      (max 0 (price forbid)) 2 := h.allE i
  apply (no.mp (pushHyp a forbid)).impI.enlarge
  · have small : price forbid ≤ k := by
      simp only [forbid,price,depth_ex,depth,Nat.max_zero] at room ⊢
      omega
    exact max_le (max_le (max_le (Nat.zero_le _) small) le_rfl) room
  · omega

/-- Use the most recent slot as a witness in any open scope, including
one with hypotheses added after the slot was introduced. -/
theorem Deriv.exFresh {p : HF.Formula (n+1)} {Θ : List (HF.Formula (n+1))}
    (a : Deriv Θ p k d) (room : price (ex p) ≤ k) :
    Deriv Θ (rename Fin.succ (ex p)) k (d+12) := by
  let forbid := HF.Formula.all (p.imp .bot)
  have h : Deriv [forbid] forbid 0 0 := .hyp List.mem_cons_self
  have no : Deriv (rename Fin.succ forbid :: Θ) (p.imp .bot)
      (max 0 (price forbid)) 2 := by
    apply h.fresh.weaken
    intro u hu
    obtain rfl := List.mem_singleton.mp hu
    exact List.mem_cons_self
  apply (no.mp (pushHyp a (rename Fin.succ forbid))).impI.enlarge
  · have small : price forbid ≤ k := by
      simp only [forbid,price,depth_ex,depth,Nat.max_zero] at room ⊢
      omega
    have rank : price (rename Fin.succ (ex p)) ≤ k := by
      rw [price,GraphKit.depth_rename]
      exact room
    exact max_le (max_le (max_le (Nat.zero_le _) small) le_rfl) rank
  · omega

theorem Deriv.exE {p : HF.Formula (n+1)} (f : Deriv Δ (ex p) k d)
    (b : Deriv (p :: Δ.map (rename Fin.succ)) (rename Fin.succ q) k e)
    (hf : price (ex p) + 64 ≤ k) (hq : price q + 64 ≤ k) :
    Deriv Δ q k (max d e + 48) := by
  let Ω := q.imp .bot :: Δ
  have lifted : Deriv (p :: Ω.map (rename Fin.succ))
      ((rename Fin.succ q).imp .bot) 0 0 := by
    apply Deriv.hyp
    exact List.mem_cons_of_mem _ List.mem_cons_self
  have body : Deriv (p :: Ω.map (rename Fin.succ)) (rename Fin.succ q) k e := by
    apply b.weaken
    intro u h
    rcases List.mem_cons.mp h with rfl | h
    · exact List.mem_cons_self
    · exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ h)
  have no := (lifted.mp body).impI.allI (Δ := Ω)
  have bad := (pushHyp f (q.imp .bot)).mp no
  apply bad.impI.classical.enlarge
  · simp only [price,depth_ex,depth,Nat.max_zero] at hf hq ⊢
    omega
  · omega

end Q5Bounds.Frontend.SetProof
