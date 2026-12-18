import Q5Bounds.Q5.Lower.Frontend.CodeComposeLevel
import Q5Bounds.Q5.Lower.Frontend.CodeSetBlock

/-! # Existential elimination with a retained guard

The witness and its two receipts share one substitution. A later extension
renames the witness and both receipts at once. The proof leaving the scope
has to be a renaming of the original goal, which excludes the fresh slot. -/
noncomputable section
namespace Q5Bounds.Frontend.SetProof
open Q5Bounds.Q5.Lower
open LaverWA0 VonNeumannArithmetic
open CodeInduction
open Force (Pf K get carry)
open SetArithmetic (rename)
open GraphKit (depth depth_ex)
open GraphKit.Orders (inLevelF)
open private Line.rename_comp from Q5Bounds.Q5.Lower.Frontend.CodeLineTheory
open private renameId from Q5Bounds.Q5.Lower.Frontend.CodeSetBlock

/-- Slot zero is the witness in both formulas. -/
structure Witness {r n : Nat} (Γ : List (HF.Formula n))
    (B P : HF.Formula (r+1)) (σ : Fin r → Fin n) (y : Fin n) (d : Nat) : Prop where
  bound : Pf Γ (rename (Fin.cases y σ) B) d
  fact : Pf Γ (rename (Fin.cases y σ) P) d

namespace Witness

variable {r n m d e : Nat} {Γ : List (HF.Formula n)} {Δ : List (HF.Formula m)}
    {f : Fin n → Fin m} {σ : Fin r → Fin n} {B P : HF.Formula (r+1)}
    {y : Fin n} {Q : HF.Formula r}

theorem map (a : Witness Γ B P σ y d) (i : Force.extend f Γ Δ) :
    Witness Δ B P (f ∘ σ) (f y) d := by
  have h : f ∘ Fin.cases y σ = Fin.cases (f y) (f ∘ σ) :=
    funext (Fin.cases rfl fun _ => rfl)
  have l := carry i a.bound
  have t := carry i a.fact
  rw [Line.rename_comp,h] at l t
  exact ⟨l,t⟩

/-- Eliminate the existential at the actual price bounds of the calculus.
Both projections are available at height 24 in the open body. -/
theorem useWithin {Ξ : List (HF.Formula r)} (h : Pf Ξ (ex (andF B P)) d)
    (s : price (ex (andF B P)) + 64 ≤ K) (q : price Q + 64 ≤ K)
    (body : ∀ {n} {Γ : List (HF.Formula n)} {σ : Fin r → Fin n},
      Force.extend σ Ξ Γ → ∀ y, Witness Γ B P σ y 24 → Pf Γ (rename σ Q) e) :
    Pf Ξ Q (max d e+48) := by
  let A := andF B P
  let Θ := A :: Ξ.map (rename Fin.succ)
  have cost : price A ≤ K := by
    rw [price,depth_ex] at s
    unfold A price
    omega
  have u : Pf Θ A 0 := get List.mem_cons_self
  have a : Witness Θ B P Fin.succ 0 24 := by
    have l : (Fin.cases (0 : Fin (r+1)) Fin.succ) = id := funext (Fin.cases rfl fun _ => rfl)
    constructor
    · rw [l,renameId]; exact u.left cost
    · rw [l,renameId]; exact u.right cost
  exact h.exE (body (Order.added A Ξ) 0 a) s q

/-- Convenience bounds for the small formulas in the forcing argument. -/
theorem use {Ξ : List (HF.Formula r)} (h : Pf Ξ (ex (andF B P)) d)
    (s : depth (andF B P) ≤ 2^250) (q : depth Q ≤ 2^250)
    (body : ∀ {n} {Γ : List (HF.Formula n)} {σ : Fin r → Fin n},
      Force.extend σ Ξ Γ → ∀ y, Witness Γ B P σ y 24 → Pf Γ (rename σ Q) e) :
    Pf Ξ Q (max d e+48) :=
  useWithin h (by rw [price,depth_ex]; unfold K; omega) (by unfold price K; omega) body

theorem rank {α : Fin r} (a : Witness Γ (inLevelF 0 α.succ) P σ y d) :
    Pf Γ (inLevelF y (σ α)) d := by
  have k := a.bound
  rw [Order.Compose.renIn] at k
  exact k

theorem mem {α : Fin r} (a : Witness Γ (.mem 0 α.succ) P σ y d) :
    Pf Γ (.mem y (σ α)) d := a.bound

theorem bounded {x : Fin r}
    (a : Witness Γ B (Order.Compose.bounded x.succ 0) σ y d) :
    Pf Γ (Order.Compose.bounded (σ x) y) d := by
  have k := a.fact
  rw [Order.Compose.renBounded] at k
  exact k

theorem entryAt {G x : Fin r} (a : Witness Γ B (entry G.succ x.succ 0) σ y d) :
    Pf Γ (entry (σ G) (σ x) y) d := a.fact

end Witness
end Q5Bounds.Frontend.SetProof
end
