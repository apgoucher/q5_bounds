import Q5Bounds.Q5.Lower.Frontend.CodeJointSymmetry

/-! # Descent by homogeneity over low parameters

To descend forcing from p to q, compare p to a condition p' compatible
with each given refinement of q. The two routes agree on the parameters.
Stability is used only after passing to a common refinement. -/
noncomputable section
namespace Q5Bounds.Frontend.SetProof.Search.Reflection.Operation.Forward.Joint.Symmetry
open Q5Bounds.Q5.Lower
open LaverWA0 VonNeumannArithmetic
open CodeInduction
open Force
open GraphKit (depth depth_rename)
open SetArithmetic (rename)
open Decide
variable {n m r d : Nat} {Γ : List (HF.Formula n)} {Δ : List (HF.Formula m)}
    {f : Fin n → Fin m} {w : Site n} {p q : Fin n}
    {σ τ : Fin r → Fin n} {u : HF.Formula r}
open private Line.Ground.depth_bound from Q5Bounds.Q5.Lower.Frontend.CodeLineGround
attribute [local irreducible] Force.tr

def Dense (Γ : List (HF.Formula n)) (w : Site n) (p q : Fin n)
    (σ : Fin r → Fin n) : Prop :=
  ∀ {m} {Δ : List (HF.Formula m)} {f : Fin n → Fin m}, Force.extend f Γ Δ →
    ∀ t, Pf Δ (Force.valid (w.map f) t) 512 → Pf Δ (edge (w.map f) t (f q)) 512 →
    (∀ {k} {Θ : List (HF.Formula k)} {g : Fin m → Fin k}, Force.extend g Δ Θ →
      ∀ p' z, Pf Θ (Force.valid (w.map (g ∘ f)) p') 512 →
      Pf Θ (Force.valid (w.map (g ∘ f)) z) 512 →
      Pf Θ (edge (w.map (g ∘ f)) z p') 512 →
      Pf Θ (edge (w.map (g ∘ f)) z (g t)) 512 →
      ∀ {R : Relation}, Incidence R →
      R Θ (w.map (g ∘ f)) (g (f p)) p' ((g ∘ f) ∘ σ) ((g ∘ f) ∘ σ) →
      Pf Θ .bot (36*T+20000)) →
    Pf Δ .bot (37*T)

theorem descend (l : Force.Laws Γ w) (h : Dense Γ w p q σ)
    (v : Pf Γ (Force.valid w q) 512) (s : depth u ≤ 9000)
    (a : Pf Γ (tr w p σ u) (36*T)) :
    Pf Γ (tr w q σ u) (38*T) := by
  apply pad (Select.stableAt (d:=37*T+10) l v (s.trans (by decide)) ?_) (by decide)
  apply belowI (d:=37*T) (by simp only [depth,B]; omega)
  intro m Δ f i t vt tq no
  unfold tr
  apply h i t vt tq
  intro k Θ g j p' z vp vz zp zt R rules rel
  have e := comp i j
  have x := ap (transfer rules rel s) (carryTr e a)
  -- Cut the expensive transfer before descending to the common refinement.
  -- The depth-dependent persistence cost is paid on the other branch.
  have y := Force.feed (σ:=(g ∘ f) ∘ σ) (a:=u) (l.map e) (pad vz (by decide))
    (s.trans (by decide)) (s.trans (by decide)) x
    (fun laws live test => Force.down laws (s.trans (by decide))
      (pad (Order.extra _ vp) (by decide)) live (pad (Order.extra _ zp) (by decide)) test)
  have n := carryTr j no
  exact pad (Select.conflictAt (s.trans (by decide)) vz zt n y)
    (by unfold cost T; omega)

end Q5Bounds.Frontend.SetProof.Search.Reflection.Operation.Forward.Joint.Symmetry
end
