import Q5Bounds.Q5.Lower.Frontend.CodeSiteRankDown

/-! # Quantify the forced transitivity test -/
noncomputable section
namespace Q5Bounds.Frontend.SetProof.Search.Reflection.Operation.Forward.Joint.Lookup.Listing
open Q5Bounds.Q5.Lower
open LaverWA0 VonNeumannArithmetic
open CodeInduction
open SetArithmetic (rename two)
open GraphKit (depth depth_and depth_ex depth_rename)
open Order.Compose (Hit Goal done level)
open Force (Pf K T Site named get ap pad carry comp)
open Decide
open Decide.CheckSeparation (describe takeTest useFilter carryDescription)
open private Line.rename_and Line.rename_ex Line.rename_comp
  from Q5Bounds.Q5.Lower.Frontend.CodeLineTheory
variable {n m d h : Nat} {Γ : List (HF.Formula n)} {Δ : List (HF.Formula m)}
  {w : Site n} {f : Fin n → Fin m} {Ω : List (HF.Formula 1)}
  {W κ L b M U x y c p : Fin n} {q : HF.Formula n}
open Measure.Pinned (targetSite)
open Prepared.Bearing.HeadSite (expanded)
open Atoms.EqLogic (memAt)
open Force (carryValid carryEdge tr)
open Foundation (carryMem)
open private Line.downF from Q5Bounds.Q5.Lower.Frontend.CodeRegion
variable {α : Fin 19 → Fin n} {s r t z : Fin n}

private theorem atomicAt {l : Nat} (w : Site n) (p : Fin n) (σ : Fin l → Fin n)
    (i j : Fin l) : tr w p σ (.mem i j) = memAt w p (σ i) (σ j) := rfl

attribute [local irreducible] tr memAt

private theorem targetMap (α : Fin 19 → Fin n) (f : Fin n → Fin m) :
    (targetSite α).map f = targetSite (f ∘ α) := rfl

private theorem siteMap {l : Nat} (w : Site n) (f : Fin n → Fin m) (g : Fin m → Fin l) :
    (w.map f).map g = w.map (g ∘ f) := rfl

private def Below (Γ : List (HF.Formula n)) (w : Site n) (U : Fin n) : Prop :=
  ∀ {m} {Δ : List (HF.Formula m)} {f : Fin n → Fin m},
    Force.extend f Γ Δ → ∀ x y p s, Pf Δ (Force.valid (w.map f) p) 512 →
    Pf Δ (Force.valid (w.map f) s) 512 → Pf Δ (Force.edge (w.map f) s p) 512 →
    Pf Δ (memAt (w.map f) p x (f U)) 512 → Pf Δ (memAt (w.map f) s y x) 512 →
    Pf Δ (memAt (w.map f) s y (f U)) (2^249+16)

private theorem belowOf (e : Force.extend α (expanded (target (site Ω))) Γ)
    (u : Universe Γ α U W M) : Below Γ (targetSite α) U := by
  intro m Δ f i x y p s vp vs sp h t
  rw [targetMap] at vp vs sp h t ⊢
  exact under (Ω:=Ω) (x:=x) (y:=y) (p:=p) (s:=s) (comp e i) (u.map i) vp vs sp h t

private theorem atPair (σ : Fin 3 → Fin n) (p : Fin n) (q : Below Γ w (σ 2)) :
    Pf Γ (tr w p σ (.imp (.mem 1 2) (.imp (.mem 0 1) (.mem 0 2))))
      (2^249+36) := by
  refine Decide.belowI (d:=2^249+26) (of_decide_eq_true rfl) ?_
  intro l Λ h a t vt _ par
  rw [atomicAt] at par
  refine Decide.belowI (d:=2^249+16) (of_decide_eq_true rfl) ?_
  intro r Ξ v b s vs sp child
  rw [atomicAt] at child ⊢
  have l := carryValid b vt
  have k := carryMem b par
  rw [siteMap] at l k vs sp child ⊢
  exact q (comp a b) (v (h (σ 1))) (v (h (σ 0))) (v t) s
    l vs sp k child

/-- Reserve the last block of height for assembling the four region laws. -/
def Component (Ω : List (HF.Formula 1)) (P : HF.Formula 1) : Prop :=
  ∀ {n} {Γ : List (HF.Formula n)} {α : Fin 19 → Fin n},
    Force.extend α (expanded (target (site Ω))) Γ →
    ∀ {U W M}, Universe Γ α U W M →
    Pf Γ (tr (targetSite α) (α 13) (fun _ => U) P) (2^251)

theorem transitivePart (Ω : List (HF.Formula 1)) : Component Ω Line.downF := by
  intro n Γ α e U W M u
  unfold Line.downF
  refine pad (Decide.forallI (d:=2^249+42) (of_decide_eq_true rfl) ?_) (by decide)
  intro m Δ f i x _
  refine Decide.forallI (d:=2^249+36) (of_decide_eq_true rfl) ?_
  intro k Θ g j y _
  have chain := comp (comp e i) j
  have q : Below Θ (targetSite (g ∘ f ∘ α)) (g (f U)) := belowOf chain ((u.map i).map j)
  rw [targetMap,targetMap]
  exact atPair (Fin.cases y (g ∘ Fin.cases x (f ∘ (fun _ : Fin 1 => U))))
    (g (f (α 13))) q

theorem transitive (Ω : List (HF.Formula 1)) : Test Ω Line.downF :=
  by
    intro n Γ α e U W M u
    exact pad (transitivePart Ω e u) (by decide)

end Q5Bounds.Frontend.SetProof.Search.Reflection.Operation.Forward.Joint.Lookup.Listing
end
