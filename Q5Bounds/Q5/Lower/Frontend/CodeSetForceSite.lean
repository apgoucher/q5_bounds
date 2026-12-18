import Q5Bounds.Q5.Lower.Frontend.CodeSetForce

/-! # The four atomic forcing laws and the order of conditions -/
noncomputable section
namespace Q5Bounds.Frontend.SetProof.Force
open Q5Bounds.Q5.Lower
open LaverWA0 VonNeumannArithmetic
open CodeInduction CodeInduction.ForcedFinish
open Q5Bounds.Choice.SetForcing
open Superhuge.GroundTransfer
open SetArithmetic (rename two three)
open GraphKit (depth depth_rename)

variable {n m r s d e k : Nat} {Γ : List (HF.Formula n)}
    {Δ : List (HF.Formula m)} {a b : HF.Formula r}
    {p q : Fin n} {σ : Fin r → Fin n}
variable {w : Site n}

abbrev T : Nat := 2^244
abbrev N (a : HF.Formula r) := a.imp .bot

inductive Atom : {r : Nat} → HF.Formula r → Prop
  | eq {r : Nat} (i j : Fin r) : Atom (.eq i j)
  | mem {r : Nat} (i j : Fin r) : Atom (.mem i j)

/-- Hypotheses on the order and its two atomic forcing predicates.
The bounds concern proof height at any substitution of condition
and name slots. No compound formula occurs as an atom. -/
structure Local (Γ : List (HF.Formula n)) (w : Site n) : Prop where
  refl (p : Fin n) : Pf Γ ((valid w p).imp (edge w p p)) T
  trans (p q u : Fin n) : Pf Γ ((valid w p).imp ((valid w q).imp ((valid w u).imp
    ((edge w u q).imp ((edge w q p).imp (edge w u p)))))) T
  down {r : Nat} {a : HF.Formula r} (atom : Atom a) (p q : Fin n) (σ : Fin r → Fin n) :
    Pf Γ ((valid w p).imp ((valid w q).imp ((edge w q p).imp
      ((tr w p σ a).imp (tr w q σ a))))) T
  regular {r : Nat} {a : HF.Formula r} (atom : Atom a) (p : Fin n) (σ : Fin r → Fin n) :
    Pf Γ ((valid w p).imp ((tr w p σ (N (N a))).imp (tr w p σ a))) T

def Laws (Γ : List (HF.Formula n)) (w : Site n) : Prop :=
  ∀ {m : Nat} {Δ : List (HF.Formula m)} {f : Fin n → Fin m}, extend f Γ Δ → Local Δ (w.map f)

theorem Laws.map {f : Fin n → Fin m} (h : Laws Γ w) (ι : extend f Γ Δ) :
    Laws Δ (w.map f) := by
  intro s Λ g j
  exact h (comp ι j)

open private renameId from Q5Bounds.Q5.Lower.Frontend.CodeSetBlock

theorem Laws.here (h : Laws Γ w) : Local Γ w := by
  have t : extend id Γ Γ := by
    intro u hu
    rwa [renameId]
  exact h t

theorem pad {u : HF.Formula n} (h : Pf Γ u d) (le : d ≤ e) : Pf Γ u e :=
  h.enlarge le_rfl le

theorem get {u : HF.Formula n} (i : u ∈ Γ) : Pf Γ u d :=
  (Deriv.hyp i).enlarge (Nat.zero_le _) (Nat.zero_le _)

theorem ap {u v : HF.Formula n} (f : Pf Γ (u.imp v) d) (x : Pf Γ u e) :
    Pf Γ v (max d e+1) :=
  (f.mp x).enlarge (max_le le_rfl le_rfl) le_rfl

theorem self (h : Laws Γ w) (v : Pf Γ (valid w p) T) : Pf Γ (edge w p p) (T+1) :=
  pad (ap (h.here.refl p) v) (by omega)

theorem topValid (Γ : List (HF.Formula n)) (w : Site n) (p : Fin n)
    (σ : Fin r → Fin n) (a : HF.Formula r) :
    Pf (below Γ w p σ a) (valid (w.map Fin.succ) 0) T :=
  get (.tail _ (.tail _ List.mem_cons_self))

theorem topEdge (Γ : List (HF.Formula n)) (w : Site n) (p : Fin n)
    (σ : Fin r → Fin n) (a : HF.Formula r) :
    Pf (below Γ w p σ a) (edge (w.map Fin.succ) 0 p.succ) T :=
  get (.tail _ List.mem_cons_self)

theorem topForced (Γ : List (HF.Formula n)) (w : Site n) (p : Fin n)
    (σ : Fin r → Fin n) (a : HF.Formula r) :
    Pf (below Γ w p σ a) (tr (w.map Fin.succ) 0 (Fin.succ ∘ σ) a) T :=
  get List.mem_cons_self

theorem topName (Γ : List (HF.Formula n)) (w : Site n) :
    Pf (binder Γ w) (named (w.map Fin.succ) 0) T :=
  get List.mem_cons_self

theorem carryEdge {f : Fin n → Fin m} (ι : extend f Γ Δ) (h : Pf Γ (edge w q p) d) :
    Pf Δ (edge (w.map f) (f q) (f p)) d :=
  carry ι h

theorem carryValid {f : Fin n → Fin m} (ι : extend f Γ Δ) (h : Pf Γ (valid w p) d) :
    Pf Δ (valid (w.map f) (f p)) d :=
  carry ι h

end Q5Bounds.Frontend.SetProof.Force
end
