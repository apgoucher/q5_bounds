import Q5Bounds.Q5.Lower.Frontend.CodeJointSymmetryAction

/-! # Local readings of the two graphs at the upper level

The graph on conditions and the graph on names both act on the
whole level. In particular an entry need not be a clean name.
All costs here concern uses after the graph laws have been proved.
-/
noncomputable section
namespace Q5Bounds.Frontend.SetProof.Search.Reflection.Operation.Forward.Joint.Symmetry.Image
open Q5Bounds.Q5.Lower
open LaverWA0 VonNeumannArithmetic
open CodeInduction
open Force Decide
open GraphKit (depth)
open SetArithmetic (rename)
variable {n m r : Nat} {Γ : List (HF.Formula n)} {Δ : List (HF.Formula m)}
    {f : Fin n → Fin m} {w : Site n} {p q x y a b J B M g G F H : Fin n}
    {σ τ : Fin r → Fin n}

/-- The three properties needed from a graph of an involution. -/
structure Perm (Γ : List (HF.Formula n)) (M J : Fin n) : Prop where
  ends : ∀ {x y}, Pf Γ (entry J x y) 512 →
    Pf Γ (.mem x M) (2^230) ∧ Pf Γ (.mem y M) (2^230)
  back : ∀ {x y}, Pf Γ (entry J x y) 512 → Pf Γ (entry J y x) (2^230)
  total : ∀ {x}, Pf Γ (.mem x M) 512 → Pf Γ (ex (entry J.succ x.succ 0)) (2^230)

structure Local (Γ : List (HF.Formula n)) (w : Site n) (M F H : Fin n) : Prop where
  conditions : Perm Γ M F
  names : Perm Γ M H
  low : ∀ {p}, Pf Γ (Force.valid w p) 512 → Pf Γ (.mem p M) (2^230)
  live : ∀ {x}, Pf Γ (Force.named w x) 512 → Pf Γ (.mem x M) (2^230)
  valid : ∀ {p q}, Pf Γ (entry F p q) 512 → Pf Γ (Force.valid w p) 512 →
    Pf Γ (Force.valid w q) (2^230)
  named : ∀ {x y}, Pf Γ (entry H x y) 512 → Pf Γ (Force.named w x) 512 →
    Pf Γ (Force.named w y) (2^230)
  edge : ∀ {p q t u}, Pf Γ (entry F p q) 512 → Pf Γ (entry F t u) 512 →
    Pf Γ (Force.valid w p) 512 → Pf Γ (Force.valid w q) 512 →
    Pf Γ (Force.edge w p t) 512 → Pf Γ (Force.edge w q u) (2^230)
  active : ∀ {p q x a y b}, Pf Γ (entry F p q) 512 → Pf Γ (entry H x a) 512 →
    Pf Γ (entry H y b) 512 → Pf Γ (Force.valid w p) 512 → Pf Γ (Force.valid w q) 512 →
    Pf Γ (Atoms.EqLogic.active w p x y) 512 → Pf Γ (Atoms.EqLogic.active w q a b) (2^230)

def Laws (Γ : List (HF.Formula n)) (w : Site n) (M F H : Fin n) : Prop :=
  ∀ {m} {Δ : List (HF.Formula m)} {f : Fin n → Fin m}, Force.extend f Γ Δ →
    Local Δ (w.map f) (f M) (f F) (f H)

theorem Laws.here (h : Laws Γ w M F H) : Local Γ w M F H := h (sameContext Γ)

theorem Laws.map (h : Laws Γ w M F H) (i : Force.extend f Γ Δ) :
    Laws Δ (w.map f) (f M) (f F) (f H) := fun j => h (comp i j)

end Q5Bounds.Frontend.SetProof.Search.Reflection.Operation.Forward.Joint.Symmetry.Image
end
