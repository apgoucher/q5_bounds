import Q5Bounds.Q5.Lower.Frontend.CodePrepared

/-! # Closure costs and the slot map for reading both pins -/
noncomputable section
namespace Q5Bounds.Frontend.SetProof.Prepared.Bearing
open Q5Bounds.Q5.Lower
open LaverWA0 VonNeumannArithmetic
open CodeInduction CodeInduction.ForcedFinish
open GraphKit

open Force
open private Paid Paid.mk Paid.split pay from Q5Bounds.Q5.Lower.Frontend.CodePrepared

private theorem triplet {n : Nat} {a b c : HF.Formula n} {Γ : List (HF.Formula n)}
    (h : depth (andF a (andF b c)) ≤ 710)
    (i : andF a (andF b c) ∈ Γ) : Pf Γ a T ∧ Pf Γ b T ∧ Pf Γ c T := by
  have k := Paid.mk (get (d := 0) i)
    ((Nat.add_le_add_left (Nat.mul_le_mul_left 4 h) 24).trans (by decide))
  obtain ⟨a,k⟩ := Paid.split k
  obtain ⟨b,c⟩ := Paid.split k
  exact ⟨pay a (by decide),pay b (by decide),pay c (by decide)⟩

private theorem seven {n : Nat} {a b c d e f g : HF.Formula n} {Γ : List (HF.Formula n)}
    (h : depth (andF a (andF b (andF c (andF d (andF e (andF f g)))))) ≤ 460)
    (i : andF a (andF b (andF c (andF d (andF e (andF f g))))) ∈ Γ) :
    Pf Γ a T ∧ Pf Γ b T ∧ Pf Γ c T ∧ Pf Γ d T ∧ Pf Γ e T ∧ Pf Γ f T ∧ Pf Γ g T := by
  have k := Paid.mk (get (d := 0) i)
    ((Nat.add_le_add_left (Nat.mul_le_mul_left 4 h) 24).trans (by decide))
  obtain ⟨a,k⟩ := Paid.split k
  obtain ⟨b,k⟩ := Paid.split k
  obtain ⟨c,k⟩ := Paid.split k
  obtain ⟨d,k⟩ := Paid.split k
  obtain ⟨e,k⟩ := Paid.split k
  obtain ⟨f,g⟩ := Paid.split k
  exact ⟨pay a (by decide),pay b (by decide),pay c (by decide),
    pay d (by decide),pay e (by decide),pay f (by decide),pay g (by decide)⟩

def shift : Fin 6 → Fin 19 := shiftSlots 14 5 ∘ shiftSlots 6 8

private theorem room {n : Nat} {u : HF.Formula n} {k : Nat} (h : depth u ≤ k)
    (hk : k ≤ 740) : price u + 64 ≤ K := by
  unfold price K
  omega

private theorem pinRoom {u : HF.Formula 19} (h : depth u ≤ 460) :
    price (telescope 14 5 u) + 64 ≤ K := by
  rw [price,telescopeDepth]
  unfold K
  omega

private theorem costs (d : Nat) :
    max T (max T (d+5*48)+3+8*48)+3 ≤ max T d+630 := by omega

end Q5Bounds.Frontend.SetProof.Prepared.Bearing
end
