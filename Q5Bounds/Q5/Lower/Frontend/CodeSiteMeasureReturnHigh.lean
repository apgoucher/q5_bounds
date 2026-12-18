import Q5Bounds.Q5.Lower.Frontend.CodeSiteMeasureResidueFinish

/-! An extended state carrying the actual upper listing and its common decision procedure. -/
noncomputable section
namespace Q5Bounds.Frontend.SetProof.Search.Reflection.Operation.Forward.Joint.Lookup.Listing.Collection
open Q5Bounds.Q5.Lower
open LaverWA0 VonNeumannArithmetic
open CodeInduction CodeInduction.ForcedFinish
open SetArithmetic (rename two three)
open GraphKit (depth)
open GraphKit.Orders (edgeF cutF carrierF)
open Order.Compose (done Hit Goal)
open Order.Compose.Joint.Ordinals
open Force (Pf T K Site valid named get pad ap carry comp carryValid carryEdge carryTr tr edge N)
open Decide
open Measure.Pinned (targetSite sourceSite)
open Prepared.Bearing.HeadSite (expanded)
open private Line.rename_comp from Q5Bounds.Q5.Lower.Frontend.CodeLineTheory
open private basis from Q5Bounds.Q5.Lower.Frontend.CodeSiteRankDown
open private Line.Ground.depth_bound from Q5Bounds.Q5.Lower.Frontend.CodeLineGround

variable {n m d h k r : Nat} {Γ : List (HF.Formula n)} {Δ : List (HF.Formula m)}
  {f : Fin n → Fin m} {Ω : List (HF.Formula 1)} {α : Fin 19 → Fin n}
  {W L M S D x y z p c q u t b : Fin n} {A B : HF.Formula r} {σ : Fin r → Fin n}
attribute [local irreducible] tr

namespace Cross

def High (Γ : List (HF.Formula n)) (α : Fin 19 → Fin n) (S : Fin n) : Prop :=
  ∃ ps W M L H, Force.extend α (expanded (target (site (Funded.inputs ps)))) Γ ∧
    Universe Γ (Upper.index α L) H W M ∧ Upper.AtHead (Funded.inputs ps) ∧
    Domain Γ α W M L S

namespace High

structure State (Γ : List (HF.Formula n)) (α : Fin 19 → Fin n) (D S : Fin n) : Prop
    extends Cross.State Γ α D S where
  high : High Γ α S

theorem State.map (s : State Γ α D S) (i : Force.extend f Γ Δ) :
    State Δ (f ∘ α) (f D) (f S) := by
  obtain ⟨ps,W,M,L,H,e,u,run,t⟩ := s.high
  exact ⟨s.toState.map i,ps,f W,f M,f L,f H,comp e i,Upper.move u i,run,t.map i⟩

open Atoms.EqLogic (memAt eqAt)
attribute [local irreducible] memAt eqAt

def Up (A : HF.Formula r) (d : Nat) : Prop :=
  ∀ {n} {Γ : List (HF.Formula n)} {α : Fin 19 → Fin n} {D S p c : Fin n} {σ : Fin r → Fin n},
    State Γ α D S → Literal.Point Γ α p c → Names Γ S σ →
    Pf Γ (tr (sourceSite α D S) c σ A) 512 → Pf Γ (tr (targetSite α) p σ A) d

def Down (A : HF.Formula r) (d : Nat) : Prop :=
  ∀ {n} {Γ : List (HF.Formula n)} {α : Fin 19 → Fin n} {D S p c : Fin n} {σ : Fin r → Fin n},
    State Γ α D S → Literal.Point Γ α p c → Names Γ S σ →
    Pf Γ (tr (targetSite α) p σ A) 512 → Pf Γ (tr (sourceSite α D S) c σ A) d

/-- If the guard holds, the new slot has a representative in the old
domain at a refinement. Use the representative by refutation. -/
def Guard (G : HF.Formula (r+1)) : Prop :=
  ∀ {n} {Γ : List (HF.Formula n)} {α : Fin 19 → Fin n} {D S p x : Fin n} {σ : Fin r → Fin n}
    {k : Nat}, 80*T ≤ k → State Γ α D S → Names Γ S σ →
    Pf Γ (Force.valid (targetSite α) p) 512 → Pf Γ (named (targetSite α) x) 512 →
    Pf Γ (tr (targetSite α) p (Fin.cases x σ) G) (2*T) →
    (∀ {m} {Δ : List (HF.Formula m)} {f : Fin n → Fin m}, Force.extend f Γ Δ →
      ∀ q y, Pf Δ (Force.valid (targetSite (f ∘ α)) q) 512 →
        Pf Δ (edge (targetSite (f ∘ α)) q (f p)) (T+5) →
        Pf Δ (.mem y (f S)) T → Pf Δ (eqAt (targetSite (f ∘ α)) q (f x) y) 512 →
        Pf Δ .bot k) → Pf Γ .bot (k+3*T)

theorem liftUp (a : Cross.Up A d) : Up A d := by
  intro n Γ α D S p c σ s
  exact a s.toState

theorem liftDown (a : Cross.Down A d) : Down A d := by
  intro n Γ α D S p c σ s
  exact a s.toState

theorem liftGuard {G : HF.Formula (r+1)} (a : Cross.Guard G) : Guard G := by
  intro n Γ α D S p x σ k hk s ns v nx yes go
  exact pad (a (le_trans (by decide) hk) s.toState ns v nx yes go) (by unfold T; omega)

end High
end Cross

end Q5Bounds.Frontend.SetProof.Search.Reflection.Operation.Forward.Joint.Lookup.Listing.Collection
end
