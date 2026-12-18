import Q5Bounds.Q5.Lower.Frontend.CodeOrderTransport

/-! # Reopening an instance of ordinary induction in any set context -/
namespace Q5Bounds.Frontend.SetProof.Foundation
open LaverWA0
open Q5Bounds.Q5.Lower.GraphKit (depth)
open Force (Pf K pad get)
open SetArithmetic (rename)
open private renameId from Q5Bounds.Q5.Lower.Frontend.CodeSetBlock

/-- Bind the slots from left to right, with the subject already bound. -/
def close : {n : Nat} → HF.Formula n → HF.Formula 0
  | 0, p => p
  | _+1, p => close (.all p)

variable {n m : Nat} {Γ : List (HF.Formula n)}

/-- Each specialization costs two levels. The variables supplied by
the assignment may repeat, including under the existing quantifiers. -/
theorem reopenAt {p : HF.Formula m} (σ : Fin m → Fin n)
    (u : depth p + m ≤ 2^252 + 32) (h : Order.closed n (close p) ∈ Γ) :
    Pf Γ (rename σ p) (2*m) := by
  induction m with
  | zero =>
    have e : σ = Fin.elim0 := funext (fun i => i.elim0)
    rw [e]
    exact get h
  | succ m ih =>
    have b : depth (.all p) + m ≤ 2^252 + 32 := by rw [depth]; omega
    have k : price (.all p) ≤ K := by unfold price K; omega
    have a := ih (p:=.all p) (σ ∘ Fin.succ) b h
    have t := a.specialise (σ 0) k
    have e : Fin.cases (σ 0) (σ ∘ Fin.succ) = σ :=
      funext (Fin.cases rfl fun _ => rfl)
    rw [e] at t
    exact pad t (by omega)

theorem reopen {p : HF.Formula n} (u : depth p ≤ 2^252) (a : n ≤ 32)
    (h : Order.closed n (close p) ∈ Γ) : Pf Γ p 128 := by
  have t := reopenAt (p:=p) id (Nat.add_le_add u a) h
  rw [renameId] at t
  exact pad t (by omega)

end Q5Bounds.Frontend.SetProof.Foundation
