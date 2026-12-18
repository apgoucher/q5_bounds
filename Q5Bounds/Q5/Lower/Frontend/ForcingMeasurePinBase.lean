import Q5Bounds.Q5.Lower.Frontend.CodeSetForceLogic
import Q5Bounds.Q5.Lower.Frontend.ForcingBearingPin

/-! # The pin step for a fixed forcing test

For a joint refinement t of the final condition q and an early condition
d, the pin gives t ≤ y for the graph image y of d. Persistence takes the
positive test from q to t in four steps. Modus ponens then contradicts
the transported negation at y. Validity of y is unnecessary here.
-/
noncomputable section
namespace Q5Bounds.Frontend.SetProof.Measure.Pinned
open Q5Bounds.Q5.Lower
open LaverWA0 VonNeumannArithmetic
open GraphKit (depth depth_ex depth_and depth_rename)
open SetArithmetic (rename)
open Prepared.Bearing
open Force (Site Laws Pf K T B tr N valid edge named extend carry carryTr carryValid carryEdge)

variable {n m r h : Nat} {Γ : List (HF.Formula n)} {Δ : List (HF.Formula m)}
  {f : Fin n → Fin m} {E F : Site n} {e p q c d t y : Fin n}
  {a : HF.Formula r} {σ τ : Fin r → Fin n}

/-- Witness t gives both final-order edges. The early d is used directly. -/
def together (F : Site n) (t q d : Fin n) :=
  andF (valid F t) (andF (edge F t q) (edge F t d))

def joint (F : Site n) (q d : Fin n) :=
  ex (together (F.map Fin.succ) 0 q.succ d.succ)

/-- Lifting from an arbitrary refinement of the early projection c. -/
def Refine (Γ : List (HF.Formula n)) (E F : Site n) (q c : Fin n) (h : Nat) : Prop :=
  ∀ {m} {Δ : List (HF.Formula m)} {f : Fin n → Fin m}, Force.extend f Γ Δ →
    ∀ d, Pf Δ (valid (E.map f) d) T → Pf Δ (edge (E.map f) d (f c)) T →
      Pf Δ (joint (F.map f) (f q) d) h

def image (e d : Fin n) := ex (entry e.succ d.succ 0)

def Total (Γ : List (HF.Formula n)) (E : Site n) (e : Fin n) (h : Nat) : Prop :=
  ∀ {m} {Δ : List (HF.Formula m)} {f : Fin n → Fin m}, Force.extend f Γ Δ →
    ∀ d, Pf Δ (valid (E.map f) d) T → Pf Δ (image (f e) d) h

/-- The graph action on one specified formula. Reflection needs the
action on the whole forced negation, including all target refinements. -/
def Moves (Γ : List (HF.Formula n)) (E F : Site n) (e : Fin n)
    (σ τ : Fin r → Fin n) (a : HF.Formula r) (h : Nat) : Prop :=
  ∀ {m} {Δ : List (HF.Formula m)} {f : Fin n → Fin m}, Force.extend f Γ Δ →
    ∀ d y, Pf Δ (valid (E.map f) d) T → Pf Δ (entry (f e) d y) 0 →
      Pf Δ (tr (E.map f) d (f ∘ σ) a) 0 → Pf Δ (tr (F.map f) y (f ∘ τ) a) h

structure At (Γ : List (HF.Formula n)) (E F : Site n) (e p q : Fin n) : Prop where
  pin : Pf Γ (Pin.test E.carrier F.carrier F.order e p) T
  final : Laws Γ F
  vp : Pf Γ (valid F p) T
  vq : Pf Γ (valid F q) T
  qp : Pf Γ (edge F q p) T

theorem At.map (A : At Γ E F e p q) (i : Force.extend f Γ Δ) :
    At Δ (E.map f) (F.map f) (f e) (f p) (f q) :=
  ⟨Pin.move A.pin i, Force.Laws.map A.final i, carryValid i A.vp, carryValid i A.vq,
    carryEdge i A.qp⟩

theorem At.belowImage (A : At Γ E F e p q) (vd : Pf Γ (valid E d) T)
    (b : Pf Γ (together F t q d) 0) (u : Pf Γ (entry e d y) 0) :
    Pf Γ (valid F t) T ∧ Pf Γ (edge F t q) T ∧ Pf Γ (edge F t y) (T+16) := by
  have vt := Force.pad (b.left (of_decide_eq_true rfl)) (show 24 ≤ T by decide)
  have z := b.right (of_decide_eq_true rfl)
  have tq := Force.pad (z.left (of_decide_eq_true rfl)) (show 48 ≤ T by decide)
  have td := z.right (of_decide_eq_true rfl)
  have tp := Force.join A.final A.vp A.vq vt tq A.qp
  have k := Pin.applyAt A.pin (Force.pad vd (show T ≤ T+5 by decide))
    (Force.pad vt (by decide)) tp (Force.pad td (by decide)) (Force.pad u (by decide))
  exact ⟨vt,tq,Force.pad k (by decide)⟩

theorem At.conflict (A : At Γ E F e p q) (vd : Pf Γ (valid E d) T)
    (b : Pf Γ (together F t q d) 0) (u : Pf Γ (entry e d y) 0)
    (sm : depth a ≤ 2^220) (large : 2*T ≤ h)
    (yes : Pf Γ (tr F q τ a) h) (no : Pf Γ (tr F y τ (N a)) h) :
    Pf Γ .bot (h+9) := by
  obtain ⟨vt,tq,ty⟩ := A.belowImage vd b u
  have pos := Force.persistBound (base:=2*T) (cap:=2^220) (by decide) (by decide)
    A.final sm A.vq vt tq large yes
  have bound : depth (N a) ≤ B+4 := by
    simp only [depth,B]
    omega
  have h₁ : T+16 ≤ h+4 := by unfold T at *; omega
  have out := Force.mp bound no (Force.pad vt ((Nat.le_add_right T 16).trans h₁))
    (Force.pad ty h₁) pos
  exact Force.pad out (by omega)

end Q5Bounds.Frontend.SetProof.Measure.Pinned
end
