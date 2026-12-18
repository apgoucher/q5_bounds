import Q5Bounds.Q5.Lower.Frontend.CodeSearchTermRename

/-! # Projecting a term graph from an existential body

The same short deduction works before and after forcing. Even if the
second subterm has a very long graph, its numerical type is unnecessary
when projecting the first one. -/
noncomputable section
namespace Q5Bounds.Frontend.SetProof.Search.Reflection
open Q5Bounds.Q5.Lower
open LaverWA0 VonNeumannArithmetic
open YesMetaZFC.Logic FirstOrder
open Item1SchemaChallenge (sig)
open MatrixEval (Arg)
open CodeInduction
open GraphKit (depth depth_rename depth_and depth_ex)
open SetArithmetic (Slots rename two three)
open Q5Bounds.Theory
open private LaverWA0.SetArithmetic.Slots.up from Q5Bounds.Theory.Arithmetic
open private Line.rename_comp Line.rename_and Line.rename_ex from Q5Bounds.Q5.Lower.Frontend.CodeLineTheory
variable {n m r : Nat} {Γ : List (HF.Formula n)} {w : Force.Site n}
    {B : SortContext sig} {a b : HF.Formula r}

open Force hiding B
open private Line.rename_number from Q5Bounds.Q5.Lower.Frontend.CodeLineTheory
attribute [local irreducible] Force.tr
namespace Project

abbrev rank : Nat := 4*(T+32)
abbrev Reads (a b : HF.Formula r) : Prop := Deriv [a] b rank 72

private theorem room (h : depth a ≤ T) : price a + 64 ≤ rank := by
  unfold price rank
  omega

theorem left (h : depth (andF a b) ≤ T) : Reads (andF a b) a := by
  have u : Deriv [andF a b] (andF a b) rank 0 :=
    (Deriv.hyp List.mem_cons_self).enlarge (Nat.zero_le _) le_rfl
  exact (u.left (by have := room h; omega)).enlarge le_rfl (by decide)

theorem right {c : HF.Formula r} (h : depth (andF a (andF b c)) ≤ T) :
    Reads (andF a (andF b c)) b := by
  let t := andF a (andF b c)
  have u : Deriv [t] t rank 0 := (Deriv.hyp List.mem_cons_self).enlarge (Nat.zero_le _) le_rfl
  have h' : depth (andF b c) ≤ T := by rw [depth_and] at h; omega
  have v := u.right (by have := room h; omega)
  exact (v.left (by have := room h'; omega)).enlarge le_rfl (by decide)

theorem outer {q : HF.Formula (r+1)}
    (h : depth (ex (andF (rename Fin.succ a) q)) ≤ T) :
    Reads (ex (andF (rename Fin.succ a) q)) a := by
  let u := andF (rename Fin.succ a) q
  have l : depth u ≤ T := by rw [depth_ex] at h; unfold u; omega
  have z : depth a ≤ T := by unfold u at l; rw [depth_and,depth_rename] at l; omega
  have a₀ : Deriv [ex u] (ex u) rank 0 :=
    (Deriv.hyp List.mem_cons_self).enlarge (Nat.zero_le _) le_rfl
  have a₁ : Deriv (u :: [ex u].map (rename Fin.succ)) u rank 0 :=
    (Deriv.hyp List.mem_cons_self).enlarge (Nat.zero_le _) le_rfl
  exact Deriv.exE (q:=a) a₀ (a₁.left (by have := room l; unfold u at *; omega)) (room h) (room z)

variable {p : Fin n} {σ : Fin r → Fin n}

theorem ground (u : Reads a b) (t : Pf Γ (rename σ a) T) :
    Pf Γ (rename σ b) (T+75) := by
  have body : Deriv (rename σ a :: Γ) (rename σ b) rank 72 := by
    apply (u.subst σ).weaken
    intro v hv
    simp only [List.map_cons,List.map_nil,List.mem_singleton] at hv
    subst v
    exact List.mem_cons_self
  have v := body.enlarge (show rank ≤ K by decide) le_rfl
  exact pad (v.inlineProof t) (by omega)

theorem forced (L : Laws Γ w) (u : Reads a b) (h : depth a ≤ T)
    (v : Pf Γ (Force.valid w p) T) (l : ∀ i, Pf Γ (named w (σ i)) T)
    (t : Pf Γ (tr w p σ a) T) : Pf Γ (tr w p σ b) (83*T) := by
  have small : ∀ x ∈ [a], depth x ≤ T+32 := by
    intro x hx
    obtain rfl := List.mem_singleton.mp hx
    omega
  have facts : ∀ x ∈ [a], Pf Γ (tr w p σ x) (82*T) := by
    intro x hx
    obtain rfl := List.mem_singleton.mp hx
    exact pad t (by decide)
  exact pad (forceFromBound (cap:=T+32) (base:=82*T) (by decide) (by decide)
    (persistBound (by decide) (by decide)) (dneBound (by decide) (by decide))
    u le_rfl small L v l facts le_rfl) (by decide)

end Project
end Q5Bounds.Frontend.SetProof.Search.Reflection
end
