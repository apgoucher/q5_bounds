import Q5Bounds.Q5.Lower.Frontend.CodeRowUnarySpanBuild
import Q5Bounds.Q5.Lower.Frontend.CodeRowUnaryBuild
import Q5Bounds.Q5.Lower.Frontend.CodeRowLogicMissingLength
import Q5Bounds.Q5.Lower.Frontend.CodeRowUnaryCounterTables

/-! # Recovering the comparison table at the actual scan

The record travels with both comparison formulas, the child arity and
the assignment used for Separation. In particular the denial concerns
the same zero as the first guard of the scan.
-/
noncomputable section
namespace Q5Bounds.Frontend.SetProof.Row.Rejection.Probe.One.Counter
open Q5Bounds.Q5.Lower
open LaverWA0 VonNeumannArithmetic
open CodeInduction
open Logic.Special.Counter (Span Length withLength)
open MP.Witness.Reach (Base)
open Strong (Pf pad)
open Source.Forcing.Arithmetic.Test (numeralF)
open DecoderArithmetic.Values (num carry succMap)
open SetArithmetic (rename)
open Logic (Paid)
open Recognize (site)
open Row.Unary.Alignment (scanned scannedMap Countertables)
open Row.Unary.Alignment.Finite (Compressed)
open Trail (Fits Small)
open private Line.rename_num from Q5Bounds.Q5.Lower.Frontend.CodeLineTheory

variable {n m : Nat} {Γ : List (HF.Formula n)} {Δ : List (HF.Formula m)}
  {g : Fin n → Fin m} {f : Fin 17 → Fin n} {head : Bool}
  {c d v x y N R l C M w s a r : Fin n}

structure Record (Γ : List (HF.Formula n)) (head : Bool) (f : Fin 17 → Fin n)
    (c d v x y N R l C M w : Fin n) : Prop where
  scope : Force.extend f seeded Γ
  paid : Paid Γ additional
  label : AddSeed.Pf Γ (numeralF (f 5) (if head then 29 else 30)) 0
  parent : Pf Γ (number c) 512
  next : AddSeed.Pf Γ (successor c N) 0
  arity : d = (if head then N else c)
  length : Length Γ R l
  range : ∃ i j, Wide Γ R v i j x y v d
  size : AddSeed.Pf Γ (number l) 0
  factor : AddSeed.Pf Γ (number M) 0
  prod : AddSeed.Pf Γ (number w) 0
  value : AddSeed.Pf Γ (number C) 0
  succ : AddSeed.Pf Γ (successor w C) 0
  data : Compressed Γ head (f (site 2)) (f (site 4)) (f (site 3)) N l M w
  denied : Pf Γ ((scanned head true (f (site 2)) (f (site 4)) (f (site 3)) N v x y).imp .bot) 0

theorem Record.map (u : Record Γ head f c d v x y N R l C M w) (j : Force.extend g Γ Δ) :
    Record Δ head (g ∘ f) (g c) (g d) (g v) (g x) (g y) (g N) (g R) (g l) (g C) (g M) (g w) := by
  have t := Strong.carry j u.denied
  rw [rename,scannedMap,rename] at t
  have z := carry j u.label
  rw [Line.rename_num] at z
  obtain ⟨i,h,p⟩ := u.range
  exact ⟨Force.comp u.scope j,u.paid.map j,z,MP.numMap j u.parent,succMap j u.next,
    by rw [u.arity,apply_ite g],u.length.map j,⟨g i,g h,p.map j⟩,num j u.size,
    num j u.factor,num j u.prod,num j u.value,succMap j u.succ,u.data.map j,t⟩

/-- The actual scan only needs closure, the auxiliary rows and the
failure of the requested comparison. -/
def Checks : Prop :=
  ∀ {n : Nat} {Γ : List (HF.Formula n)} {f : Fin 17 → Fin n} {head : Bool}
    {c d v x y N R l C M w : Fin n},
    Record Γ head f c d v x y N R l C M w →
    ∀ L Z l₀ D M₀ a r,
    Bounded Γ L (f 12) (f 11) (f 6) (f 5) (f 4) →
    Small Γ L R (2^230) → Small Γ L l (2^230) → Small Γ L C (2^230) → Small Γ L M (2^230) →
    let σ := table (One.slots L Z (f 12) l₀ D M₀ (f 11) (f 6) (f 5) (f 4) c d v x y a r) R l C M
    Fits Γ (check.view σ MatrixEval.RejectPath.Unary.extraCheck) bound ∧
    Fits Γ (check.view σ MatrixEval.RejectPath.Unary.closeCheck) bound ∧
    Fits Γ (check.view σ fails) bound

theorem Record.missing (u : Record Γ head f c d v x y N R l C M w)
    (t : Checks) (p : Packet Γ s R l C M) : Missing Γ f c d v x y a r s := by
  refine p.missing ?_
  intro m Δ g j A L Z l₀ D M₀ bounds H
  obtain ⟨i,h,pref⟩ := u.range
  obtain ⟨s₁,s₂,s₃,s₄⟩ := p.access j A bounds.nl H
  have guards := (pref.map j).tests (L:=L) (Z:=Z) (X:=g (f 12)) (l₀:=l₀) (D:=D) (M₀:=M₀)
    (j:=g (f 11)) (h:=g (f 6)) (k:=g (f 5)) (u:=g (f 4)) (c:=g c)
    (t:=g a) (r:=g r) (l:=g l) (C:=g C) (M:=g M) A
  exact ⟨guards.1,guards.2.1,guards.2.2,t (u.map j) L Z l₀ D M₀ (g a) (g r)
    bounds s₁ s₂ s₃ s₄⟩

end Q5Bounds.Frontend.SetProof.Row.Rejection.Probe.One.Counter
end
