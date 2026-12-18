import Q5Bounds.Q5.Lower.Frontend.CodeInitialExclusionOpen
import Q5Bounds.Q5.Lower.Frontend.CodeHeadLocal

/-! # Reading a forced first failure at one condition

Conjunction is negatively encoded. Each opening can refine the head,
so carry the earlier components to the final head by persistence.
-/
noncomputable section
namespace Q5Bounds.Frontend.SetProof.GraphCollect.Assemble.Gap.Early.Index.DC.Exclusion
open Q5Bounds.Q5 Q5Bounds.Q5.Lower
open LaverWA0 VonNeumannArithmetic
open CodeInduction
open GraphKit (depth depth_and)
open SetArithmetic (three)
open Force (Pf pad carry comp Site carryValid carryEdge)
open DC.First (tr nonemptyF descend carryAt)
open Q5Bounds.Choice (solution)
open private Q5Bounds.Choice.total from Q5Bounds.Choice.Dependent
open HeadForcing.Dependent (openBoth)
variable {n m d k : Nat} {Γ : List (HF.Formula n)} {Δ : List (HF.Formula m)}
  {w : Site n} {f : Fin n → Fin m}
  {C D N p r x t W κ η T q : Fin n} {σ : Fin 3 → Fin n}

structure Pieces (Γ : List (HF.Formula n)) (p C D r x t : Fin n) : Prop where
  previous : Pf Γ (tr p C D (three r x t) First.previous) (2^241)
  inhabited : Pf Γ (tr p C D (three r x t) nonemptyF) (2^241)
  total : Pf Γ (tr p C D (three r x t) Q5Bounds.Choice.total) (2^241)
  denied : Pf Γ (tr p C D (three r x t) (.imp solution .bot)) (2^241)

theorem Pieces.map (h : Pieces Γ p C D r x t) (i : Force.extend f Γ Δ) :
    Pieces Δ (f p) (f C) (f D) (f r) (f x) (f t) := by
  have a := carryAt i h.previous
  have b := carryAt i h.inhabited
  have c := carryAt i h.total
  have e := carryAt i h.denied
  rw [SetArithmetic.three_map] at a b c e
  exact ⟨a,b,c,e⟩

theorem keep {q : Fin m} {a : HF.Formula 3} (g : First.Guarded a) (sz : depth a ≤ 140)
    (o : Force.Preorder Γ w) (vp : Pf Γ (Force.valid w p) 0)
    (i : Force.extend f Γ Δ) (vq : Pf Δ (Force.valid (w.map f) q) 0)
    (edge : Pf Δ (Force.edge (w.map f) q (f p)) (2^239))
    (u : Pf Γ (tr p w.carrier w.order σ a) (2^240+k)) :
    Pf Δ (tr q (f w.carrier) (f w.order) (f ∘ σ) a) (2^240+(k+1500)) := by
  have h := descend (o.map i) g sz
    (pad (carryValid i vp) (by decide)) (pad vq (by decide)) edge (carryAt i u)
  exact pad h (by omega)

end Q5Bounds.Frontend.SetProof.GraphCollect.Assemble.Gap.Early.Index.DC.Exclusion
end
