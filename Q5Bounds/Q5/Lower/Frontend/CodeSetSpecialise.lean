import Q5Bounds.Q5.Lower.Frontend.CodeSetLogic

/-! # Bounding set formulas and specializing under a renaming -/
namespace Q5Bounds.Frontend.SetProof
open Q5Bounds.Q5.Lower
open LaverWA0
open SetArithmetic (rename)
open GraphKit (depth depth_rename)
open private CodeInduction.Line.rename_comp from Q5Bounds.Q5.Lower.Frontend.CodeLineTheory

variable {n m k d r B : Nat}

/-- A hypothesis contributes its own depth. Modus ponens takes a
subformula of its implication, and substitution preserves depth. -/
theorem Deriv.depth_le {Δ : List (HF.Formula n)} {p : HF.Formula n}
    (a : Deriv Δ p r d) (hyps : ∀ u ∈ Δ, depth u ≤ B) (room : r ≤ B) : depth p ≤ B := by
  induction a with
  | hyp i => exact hyps _ i
  | impI _ _ | classical _ _ | allI _ _ =>
    unfold price at room
    omega
  | mp _ _ ih _ =>
    have h := ih hyps (le_trans (le_max_left ..) room)
    rw [depth] at h
    omega
  | allE _ _ _ =>
    rw [depth_rename]
    rw [price,depth] at room
    omega
  | subst _ σ ih =>
    rw [depth_rename]
    apply ih _ room
    intro u hu
    have h := hyps _ (List.mem_map_of_mem (f := rename σ) hu)
    rw [depth_rename] at h
    exact h
  | weaken _ incl ih => exact ih (fun u hu => hyps u (incl u hu)) room
  | enlarge _ rank _ ih => exact ih hyps (rank.trans room)

/-- Specialization fills the bound slot and keeps the old renaming
on every free slot, even when it identifies variables. -/
theorem Deriv.specialise {Δ : List (HF.Formula m)} {p : HF.Formula (n+1)}
    {ρ : Fin n → Fin m} (a : Deriv Δ (rename ρ (.all p)) k d)
    (i : Fin m) (h : price (.all p) ≤ k) :
    Deriv Δ (rename (Fin.cases i ρ) p) k (d+2) := by
  rw [rename] at a
  have t := a.allE i
  have eq : atSlot i ∘ Fin.cases 0 (Fin.succ ∘ ρ) = Fin.cases i ρ :=
    funext (Fin.cases rfl fun _ => rfl)
  rw [CodeInduction.Line.rename_comp,eq] at t
  apply t.enlarge _ le_rfl
  exact max_le le_rfl (by simpa only [price,depth,depth_rename] using h)

end Q5Bounds.Frontend.SetProof
