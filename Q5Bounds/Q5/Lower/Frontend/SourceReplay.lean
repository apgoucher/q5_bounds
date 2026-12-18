import Q5Bounds.Q5.Lower.Frontend.Meter

/-! # Bounds on the rank and height of a source deduction -/
namespace Q5Bounds.Frontend.Source
open LaverWA0 YesMetaZFC.Logic YesMetaZFC.Logic.FirstOrder
open ScopeCalculus CutoffCompactness MoveLive

variable {K : Ctx} {k d : Nat} {Γ : Assumptions K}

def Deduction (Γ : Assumptions K) (a : Form K) (k d : Nat) : Prop :=
  ∃ p : Proof Γ a, p.rank ≤ k ∧ p.height ≤ d

theorem Deduction.enlarge {a : Form K} {r e : Nat}
    (x : Deduction Γ a k d) (rank : k ≤ r) (height : d ≤ e) :
    Deduction Γ a r e := by
  obtain ⟨p,p₁,p₂⟩ := x
  exact ⟨p,p₁.trans rank,p₂.trans height⟩

end Q5Bounds.Frontend.Source
