import Q5Bounds.Q5.Lower.Frontend.ForcingBearingStep

/-! # Specializing a saved universal deduction after a change of parameters -/
noncomputable section
namespace Q5Bounds.Frontend.SetProof.Prepared.Bearing.HeadSite
open Q5Bounds.Q5.Lower
open LaverWA0 VonNeumannArithmetic
open CodeInduction CodeInduction.ForcedFinish
open Source.Forcing Source.Forcing.Realize
open Q5Bounds.Choice.SetForcing
open SetArithmetic (rename two three)
open GraphKit
open Force
open private Line.rename_comp Line.rename_and
  from Q5Bounds.Q5.Lower.Frontend.CodeLineTheory

namespace Saved
variable {n m k d : Nat} {Γ : List (HF.Formula n)} {Δ : List (HF.Formula m)}
  {ρ : Fin k → Fin n} {p q : HF.Formula k}

/-- Keep the formula separate from its assignment through all specializations. -/
structure At (Γ : List (HF.Formula n)) (ρ : Fin k → Fin n) (p : HF.Formula k)
    (d : Nat) : Prop where
  pf : Pf Γ (rename ρ p) d
  size : depth p ≤ 560

private theorem room {p : HF.Formula k} (h : depth p ≤ 560) : price p ≤ K := by
  unfold price K
  omega

theorem At.map {f : Fin n → Fin m} (a : At Γ ρ p d) (i : Force.extend f Γ Δ) :
    At Δ (f ∘ ρ) p d := by
  refine ⟨?_,a.size⟩
  rw [← Line.rename_comp]
  exact carry i a.pf

theorem At.inst {b : HF.Formula (k+1)} (a : At Γ ρ (.all b) d) (i : Fin n) :
    At Γ (Fin.cases i ρ) b (d+2) := by
  refine ⟨a.pf.specialise i (room a.size),?_⟩
  have r := a.size
  rw [depth] at r
  omega

theorem At.split (a : At Γ ρ (andF p q) d) :
    At Γ ρ p (d+24) ∧ At Γ ρ q (d+24) := by
  have h := a.pf
  have cap : price (rename ρ (andF p q)) ≤ K := by
    rw [price,depth_rename]
    exact room a.size
  rw [Line.rename_and] at h cap
  have b := a.size
  rw [depth_and] at b
  exact ⟨⟨h.left cap,by omega⟩,⟨h.right cap,by omega⟩⟩

theorem At.read {j : Nat} {σ : Fin j → Fin k} {u : HF.Formula j}
    (a : At Γ ρ (rename σ u) d) : At Γ (ρ ∘ σ) u d := by
  have b := a.size
  rw [depth_rename] at b
  refine ⟨?_,b⟩
  rw [← Line.rename_comp]
  exact a.pf

theorem At.left (a : At Γ ρ (andF p q) d) : At Γ ρ p (d+24) := a.split.1
theorem At.right (a : At Γ ρ (andF p q) d) : At Γ ρ q (d+24) := a.split.2

theorem At.raise {e : Nat} (a : At Γ ρ p d) (b : d ≤ e) : At Γ ρ p e :=
  ⟨pad a.pf b,a.size⟩

end Saved

end Q5Bounds.Frontend.SetProof.Prepared.Bearing.HeadSite
end
