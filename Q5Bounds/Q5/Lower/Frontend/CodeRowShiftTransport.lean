import Q5Bounds.Q5.Lower.Frontend.CodeRowShiftSpec

/-! # A shifted row respects both of its variable output slots -/
noncomputable section
namespace Q5Bounds.Frontend.SetProof.Row.Unary.Alignment
open Q5Bounds.Q5.Lower
open LaverWA0 VonNeumannArithmetic
open CodeInduction
open SetArithmetic (rename three)
open GraphKit (depth)
open Strong (Pf pad ap)
variable {n : Nat} {Γ : List (HF.Formula n)} {i T N v x h τ : Fin n}

theorem transport (E : Order.EqEnv Γ)
    (l : Pf Γ (.eq i N) 24) (r : Pf Γ (.eq x v) 24)
    (a : Pf Γ (shiftValue T τ h N v) 0) : Pf Γ (shiftValue T τ h i x) 10000 := by
  let f : Fin 5 → Fin n := Fin.cases T (Fin.cases τ (three h N v))
  let g : Fin 5 → Fin n := Fin.cases T (Fin.cases τ (three h i x))
  have refl (z : Fin n) : Pf Γ (.eq z z) 29 :=
    pad (Order.AtRank.refl (by decide) E z) (by decide)
  have m : Order.AtRank.Agree Strong.K Γ f g 29 := by
    refine Fin.cases ?_ (Fin.cases ?_ (Fin.cases ?_ (Fin.cases ?_
      (Fin.cases ?_ fun j => j.elim0))))
    · exact ⟨refl T,refl T⟩
    · exact ⟨refl τ,refl τ⟩
    · exact ⟨refl h,refl h⟩
    · exact ⟨Order.AtRank.symm (by decide) E l,pad l (by decide)⟩
    · exact ⟨Order.AtRank.symm (by decide) E r,pad r (by decide)⟩
  let q := shiftValue (0 : Fin 5) 1 2 3 4
  have sz : depth q ≤ 165 := shiftTight ..
  have z := Order.AtRank.congr E q (by unfold Strong.K; omega) _ _ m (by decide)
  unfold q at z
  rw [shiftValueMap,shiftValueMap] at z
  exact pad (ap z a) (by unfold q at sz; omega)

end Q5Bounds.Frontend.SetProof.Row.Unary.Alignment
end
