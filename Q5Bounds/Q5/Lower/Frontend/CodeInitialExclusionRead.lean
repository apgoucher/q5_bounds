import Q5Bounds.Q5.Lower.Frontend.CodeInitialExclusionFour

/-! # Reading the four pieces of a local failure at a common refinement -/
noncomputable section
namespace Q5Bounds.Frontend.SetProof.GraphCollect.Assemble.Gap.Early.Index.DC.Exclusion
open Q5Bounds.Q5 Q5Bounds.Q5.Lower
open LaverWA0 VonNeumannArithmetic
open CodeInduction
open GraphKit (depth depth_and depth_ex depth_rename)
open SetArithmetic (three)
open Force (Pf pad)
open DC.First (previous nonemptyF)
open Q5Bounds.Choice (solution)
open private Q5Bounds.Choice.total from Q5Bounds.Choice.Dependent

variable {n d : Nat} {Γ : List (HF.Formula n)} {C D N p r x t W κ η T : Fin n}

theorem LocalFailure.read (s : LocalFailure Γ W κ p t η r x C D T)
    (o : Force.Preorder Γ ⟨C,D,N⟩)
    (body : ∀ {m} {Δ : List (HF.Formula m)} {f : Fin n → Fin m}, Force.extend f Γ Δ →
      ∀ q, Pf Δ (.mem q (f C)) 0 → Pf Δ (entry (f D) q (f p)) (2^239+32) →
        Pieces Δ q (f C) (f D) (f r) (f x) (f t) → Pf Δ .bot d) :
    Pf Γ .bot (max d (2^240)+100) := by
  have sz : depth (andF previous (andF nonemptyF
      (andF Q5Bounds.Choice.total (.imp solution .bot)))) ≤ 140 := by
    simp only [previous,nonemptyF,depth_and,depth,depth_rename,depth_ex]
    decide +kernel
  refine readFour (A:=previous) (B:=nonemptyF) (J:=Q5Bounds.Choice.total) (Q:=.imp solution .bot)
    (σ:=three r x t) (.every .arrow) .arrow (.every .arrow)
    sz o (pad s.valid (by decide)) s.failure ?_
  intro a Ξ y j b v e h₁ h₂ h₃ h₄
  rw [SetArithmetic.three_map] at h₁ h₂ h₃ h₄
  exact body j b v e ⟨h₁,h₂,h₃,h₄⟩

end Q5Bounds.Frontend.SetProof.GraphCollect.Assemble.Gap.Early.Index.DC.Exclusion
end
