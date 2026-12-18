import Q5Bounds.Q5.Lower.Frontend.CodeSearchFixedPure
import Q5Bounds.Q5.Lower.Frontend.CodeForcedUniqueExt

/-! # The three numerical typing laws in both interpretations -/
noncomputable section
namespace Q5Bounds.Frontend.SetProof.Search.Reflection.NumberLaws
open Q5Bounds.Q5.Lower
open LaverWA0 VonNeumannArithmetic
open SetArithmetic (rename)
open GraphKit (depth)
variable {n : Nat} {Γ : List (HF.Formula n)}

open Force
variable {w : Site n} {p : Fin n} {φ : HF.Formula 0} {d : Nat}

private theorem ordinary (E : Order.EqEnv Γ) (ext : Order.closed n GroundMatrix.Equality.extF ∈ Γ)
    (a : AddSeed.Pf Pure.theory φ d) (small : d ≤ 612) :
    Pf Γ (Order.closed n φ) (80*T) := by
  have h : ∀ u ∈ Pure.theory.map (rename (Fin.elim0 : Fin 0 → Fin n)), u ∈ Γ := by
    intro u hu
    obtain ⟨b,hb,rfl⟩ := List.mem_map.mp hu
    simp only [Pure.theory,List.mem_cons,List.not_mem_nil,or_false] at hb
    rcases hb with rfl | rfl | rfl | rfl | rfl
    · exact E.r
    · exact E.s
    · exact E.t
    · exact E.m
    · exact ext
  exact ((a.subst Fin.elim0).weaken h).enlarge (by decide) (small.trans (by decide))

theorem ground (E : Order.EqEnv Γ) (ext : Order.closed n GroundMatrix.Equality.extF ∈ Γ) :
    Ground Γ :=
  ⟨ordinary E ext Pure.eqn (by decide),ordinary E ext Pure.base (by decide),
    ordinary E ext Pure.step le_rfl⟩

attribute [local irreducible] Force.tr

private theorem size : ∀ u ∈ Pure.theory, depth u ≤ 2^238 := by
  intro u hu
  simp only [Pure.theory,List.mem_cons,List.not_mem_nil,or_false] at hu
  rcases hu with rfl | rfl | rfl | rfl | rfl <;> exact of_decide_eq_true rfl

private theorem supply (e : ForcedUnique.Equalities Γ w p (2^247+46)) :
    ∀ u ∈ Pure.theory, Pf Γ (tr w p Fin.elim0 u) (2^247+46) := by
  intro u hu
  simp only [Pure.theory,List.mem_cons,List.not_mem_nil,or_false] at hu
  rcases hu with rfl | rfl | rfl | rfl | rfl
  · exact e.refl
  · exact e.symm
  · exact e.trans
  · exact e.mem
  · exact e.ext

private theorem translate (L : Laws Γ w) (vp : Pf Γ (Force.valid w p) T)
    (e : ForcedUnique.Equalities Γ w p (2^247+46))
    (a : AddSeed.Pf Pure.theory φ d) (small : d ≤ 612) :
    Pf Γ (tr w p Fin.elim0 φ) (80*T) := by
  apply pad (forceFromBound (cap:=2^238) (base:=3*T) (by decide) (by decide)
    (persistBound (by decide) (by decide)) (dneBound (by decide) (by decide))
    a (by decide) size L vp (fun i => i.elim0) (supply e) (by decide))
  unfold T; omega

theorem forced (A : Foundation.Data Γ w) (C : Decide.NameClosure Γ w)
    (vp : Pf Γ (Force.valid w p) T) : Forced Γ w p := by
  have e := ForcedUnique.equalities A C vp le_rfl
  exact ⟨translate A.order vp e Pure.eqn (by decide),translate A.order vp e Pure.base (by decide),
    translate A.order vp e Pure.step le_rfl⟩

end Q5Bounds.Frontend.SetProof.Search.Reflection.NumberLaws
end
