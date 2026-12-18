import Q5Bounds.Q5.Lower.Frontend.CodeSiteTagSchemeAddress

/-! # The intervals used by the schema scanner's two atomic arguments -/
noncomputable section
namespace Q5Bounds.Frontend.SetProof.Prepared.Tag.Scheme
open Q5Bounds.Q5.Lower
open LaverWA0 VonNeumannArithmetic
open CodeInduction Row Row.Rejection
open Strong (Pf carry)
variable {n m : Nat} {Γ : List (HF.Formula n)} {Δ : List (HF.Formula m)}
    {f : Fin n → Fin m} {r s t i j : Fin n} {k : Bool}

def Slot (Γ : List (HF.Formula n)) (k : Bool) (r s t i j : Fin n) : Prop :=
  (Pf Γ (.mem i (if k then s else r)) 0 ∧ Pf Γ (.eq j i) 0) ∨
  (Pf Γ ((HF.Formula.mem i t).imp .bot) 0 ∧ Pf Γ (shift k i j) 0)

theorem Slot.map (a : Slot Γ k r s t i j) (u : Force.extend f Γ Δ) :
    Slot Δ k (f r) (f s) (f t) (f i) (f j) := by
  rcases a with ⟨l,h⟩ | ⟨l,h⟩
  · refine Or.inl ⟨?_,carry u h⟩
    cases k <;> exact carry u l
  · have v := carry u h
    rw [shiftMap] at v
    exact Or.inr ⟨carry u l,v⟩

end Q5Bounds.Frontend.SetProof.Prepared.Tag.Scheme
end
