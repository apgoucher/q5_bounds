import Q5Bounds.Q5.Lower.Frontend.CodeSiteMeasureCompareFirst
import Q5Bounds.Q5.Lower.Frontend.CodeSitePureRegular

/-! # Two ambient inductions at the actual forcing site -/
noncomputable section
namespace Q5Bounds.Frontend.SetProof.Measure.Seed.Support.Pick.Comparison
open Q5Bounds.Q5.Lower
open LaverWA0 VonNeumannArithmetic
open CodeInduction
open Line.Ground (inductionF depth_induction)
open Q5Bounds.Frontend.SetProof.Order (closed EqEnv)
open SetArithmetic (rename two)
open Force (Pf Site tr)
open GraphKit (depth)
open Foundation.Chain (onNames box twice nameProof)
open private Line.rename_comp from Q5Bounds.Q5.Lower.Frontend.CodeLineTheory
open private Force.trRename from Q5Bounds.Q5.Lower.Frontend.CodeSetForceProof

variable {n : Nat} {Γ : List (HF.Formula n)} {w : Site n}
  {u : HF.Formula 3} {p : Fin n}

private def w₀ : Site 5 := ⟨0,1,2⟩
private def σ₀ : Fin 2 → Fin 5 := two 3 4
private def φ (u : HF.Formula 3) := box (box (onNames w₀ σ₀ u))

private theorem small (s : depth u ≤ Foundation.F) : depth (φ u) ≤ 2^251 := by
  apply twice
  exact (Foundation.claimDepth ((w₀.map Fin.succ).map Fin.succ) (Fin.succ (0 : Fin 6)) 0
    (Fin.succ ∘ Fin.succ ∘ σ₀) s).trans (by decide)

def registration (u : HF.Formula 3) (s : depth u ≤ Foundation.F) :=
  GroundRules.Rule.induct (φ u) (by decide) (small s)

private def facts (s : depth u ≤ Foundation.F) :=
  [(registration u s).sentence,Order.eqRefl,Order.eqSymm,Order.eqTrans,Order.eqMem]
private def fixed (s : depth u ≤ Foundation.F) := (facts s).map (closed 5)

private theorem seed (s : depth u ≤ Foundation.F) :
    Pf (fixed s) (Foundation.rule w₀ σ₀ u) Foundation.D := by
  have eqs : EqEnv (fixed s) :=
    ⟨List.get_mem (fixed s) (1 : Fin 5),List.get_mem (fixed s) (2 : Fin 5),
     List.get_mem (fixed s) (3 : Fin 5),List.get_mem (fixed s) (4 : Fin 5)⟩
  have h : closed 5 (registration u s).sentence ∈ fixed s := List.get_mem (fixed s) (0 : Fin 5)
  apply nameProof eqs s
  refine Foundation.reopen (p:=inductionF (φ u)) ?_ (by decide) ?_
  · rw [depth_induction]
    exact (Nat.add_le_add_right (small s) 5).trans (by decide)
  · have r := List.mem_map_of_mem (f:=rename Fin.succ) h
    rw [closed,Line.rename_comp,show Fin.succ ∘ (Fin.elim0 : Fin 0 → Fin 5) =
      Fin.elim0 from funext (fun j => j.elim0)] at r
    exact r

private def slots (s : Site n) (σ : Fin 2 → Fin n) : Fin 5 → Fin n :=
  Fin.cases s.carrier (Fin.cases s.order (Fin.cases s.names σ))

private theorem good (w : Site n) (σ : Fin 2 → Fin n) : slots w σ ∘ σ₀ = σ := by
  funext i
  refine Fin.cases ?_ (fun j => ?_) i
  · rfl
  · refine Fin.cases ?_ (fun k => k.elim0) j
    rfl

private theorem atNames (s : depth u ≤ Foundation.F) (eqs : EqEnv Γ)
    (reg : closed n (registration u s).sentence ∈ Γ) (w : Site n) (σ : Fin 2 → Fin n) :
    Pf Γ (Foundation.rule w σ u) Foundation.D := by
  have a := (seed s).subst (slots w σ)
  rw [Foundation.renRule,good] at a
  apply a.weaken
  intro v i
  obtain ⟨_,h,rfl⟩ := List.mem_map.mp i
  obtain ⟨p,z,rfl⟩ := List.mem_map.mp h
  rw [closed,Line.rename_comp,show slots w σ ∘ (Fin.elim0 : Fin 0 → Fin 5) = Fin.elim0
    from funext (fun j => j.elim0)]
  simp only [facts,List.mem_cons,List.not_mem_nil,or_false] at z
  rcases z with rfl|rfl|rfl|rfl|rfl
  · exact reg
  · exact eqs.r
  · exact eqs.s
  · exact eqs.t
  · exact eqs.m

def rules := [registration outer (by decide), registration inner (by decide)]

attribute [local irreducible] Force.tr

theorem outerAt (A : Foundation.Data Γ w) (eqs : EqEnv Γ) (r : GroundRules.Ready Γ rules)
    (ρ : Fin 7 → Fin n) (p : Fin n) :
    Pf Γ (tr w p ρ (rename (two 0 1) (inductionF outer))) (Foundation.D + 30) := by
  rw [Force.trRename]
  exact Foundation.forceInduction A (by decide)
    (atNames (u:=outer) (by decide) eqs (r _ List.mem_cons_self) _ _) _

theorem innerAt (A : Foundation.Data Γ w) (eqs : EqEnv Γ) (r : GroundRules.Ready Γ rules)
    (ρ : Fin 7 → Fin n) (p : Fin n) :
    Pf Γ (tr w p ρ (closed 7 reverseLaw)) (Foundation.D + 42) := by
  rw [closed,Force.trRename]
  unfold reverseLaw
  refine Decide.forallI (d:=Foundation.D+36) (by decide) ?_
  intro m Δ f i y _
  refine Decide.forallI (d:=Foundation.D+30) (by decide) ?_
  intro l Λ g j x _
  have k := Force.comp i j
  exact Foundation.forceInduction ((A.map i).map j) (by decide)
    (atNames (u:=inner) (by decide) (eqs.map k) (r.map k _ (.tail _ List.mem_cons_self)) _ _) _

end Q5Bounds.Frontend.SetProof.Measure.Seed.Support.Pick.Comparison
end
