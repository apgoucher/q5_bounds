import Q5Bounds.Q5.Lower.Frontend.CodeRowUnarySubstBuild
import Q5Bounds.Q5.Lower.Frontend.CodeRowUnarySubstRows
import Q5Bounds.Q5.Lower.Frontend.CodeRowUnarySpanBuild
import Q5Bounds.Q5.Lower.Frontend.CodeRowLogicMissingLength

/-! # The substitution packet at an arbitrary later scan

The failed goal is either formula agreement at depth zero or validity of
the replacement vector. Both failures use the same five-field predicate,
with the same arity and vector. Only the address of the failed test varies.
-/
noncomputable section
namespace Q5Bounds.Frontend.SetProof.Row.Rejection.Probe.One.Counter.Sub
open Q5Bounds.Q5.Lower
open LaverWA0 VonNeumannArithmetic
open CodeInduction
open Logic.Special.Counter (Length)
open MP.Witness.Reach (Base)
open Strong (Pf pad)
open Source.Forcing.Arithmetic.Test (numeralF)
open DecoderArithmetic.Values (num carry succMap)
open SetArithmetic (rename)
open Logic (Paid)
open Recognize (site)
open Row.Unary.Subst (request compareMap validMap Countertables)
open Row.Unary.Subst.Finite (Compressed)
open Trail (Fits Small)
open private Line.rename_num from Q5Bounds.Q5.Lower.Frontend.CodeLineTheory

variable {n m : Nat} {Γ : List (HF.Formula n)} {Δ : List (HF.Formula m)}
  {g : Fin n → Fin m} {f : Fin 17 → Fin n} {formula : Bool}
  {c d v x y z R l C M w s r : Fin n}

structure Record (Γ : List (HF.Formula n)) (formula : Bool) (f : Fin 17 → Fin n)
    (c d v x y z R l C M w : Fin n) : Prop where
  scope : Force.extend f seeded Γ
  paid : Paid Γ additional
  label : AddSeed.Pf Γ (numeralF (f 5) 31) 0
  parent : Pf Γ (number c) 512
  length : Length Γ R l
  range : ∃ i j, Wide Γ R z i j x y v d
  size : AddSeed.Pf Γ (number l) 0
  factor : AddSeed.Pf Γ (number M) 0
  prod : AddSeed.Pf Γ (number w) 0
  value : AddSeed.Pf Γ (number C) 0
  succ : AddSeed.Pf Γ (successor w C) 0
  data : Compressed Γ (f (site 2)) (f (site 4)) (f (site 3)) d v l M w
  denied : Pf Γ ((request formula (f (site 2)) (f (site 4)) (f (site 3)) d v z x y).imp .bot) 0

theorem requestMap {U T D : Fin n} (g : Fin n → Fin m) :
    rename g (request formula U T D d v z x y) =
      request formula (g U) (g T) (g D) (g d) (g v) (g z) (g x) (g y) := by
  cases formula
  · exact validMap g
  exact compareMap (formula:=true) g

theorem Record.map (u : Record Γ formula f c d v x y z R l C M w) (j : Force.extend g Γ Δ) :
    Record Δ formula (g ∘ f) (g c) (g d) (g v) (g x) (g y) (g z) (g R) (g l) (g C) (g M) (g w) := by
  have t := Strong.carry j u.denied
  rw [rename,requestMap,rename] at t
  have z := carry j u.label
  rw [Line.rename_num] at z
  obtain ⟨i,h,p⟩ := u.range
  exact ⟨Force.comp u.scope j,u.paid.map j,z,MP.numMap j u.parent,
    u.length.map j,⟨g i,g h,p.map j⟩,num j u.size,
    num j u.factor,num j u.prod,num j u.value,succMap j u.succ,u.data.map j,t⟩

def Checks : Prop :=
  ∀ {n : Nat} {Γ : List (HF.Formula n)} {f : Fin 17 → Fin n} {formula : Bool}
    {c d v x y z R l C M w : Fin n},
    Record Γ formula f c d v x y z R l C M w →
    ∀ L Z l₀ D M₀ r,
    Bounded Γ L (f 12) (f 11) (f 6) (f 5) (f 4) →
    Small Γ L R (2^230) → Small Γ L l (2^230) → Small Γ L C (2^230) → Small Γ L M (2^230) →
    let σ := table (One.slots L Z (f 12) l₀ D M₀ (f 11) (f 6) (f 5) (f 4) c d v x y v r) R l C M
    Fits Γ (check.view σ MatrixEval.RejectPath.Unary.extraCheck) bound ∧
    Fits Γ (check.view σ MatrixEval.RejectPath.Unary.closeCheck) bound ∧
    Fits Γ (check.view σ fails) bound

theorem Record.missing (u : Record Γ formula f c d v x y z R l C M w)
    (t : Checks) (p : Packet Γ s R l C M) : Missing Γ f c d v x y v r s := by
  refine p.missing ?_
  intro m Δ g j A L Z l₀ D M₀ bounds H
  obtain ⟨i,h,pref⟩ := u.range
  obtain ⟨s₁,s₂,s₃,s₄⟩ := p.access j A bounds.nl H
  have guards := (pref.map j).tests (L:=L) (Z:=Z) (X:=g (f 12)) (l₀:=l₀) (D:=D) (M₀:=M₀)
    (j:=g (f 11)) (h:=g (f 6)) (k:=g (f 5)) (u:=g (f 4)) (c:=g c)
    (t:=g v) (r:=g r) (l:=g l) (C:=g C) (M:=g M) A
  exact ⟨guards.1,guards.2.1,guards.2.2,t (u.map j) L Z l₀ D M₀ (g r)
    bounds s₁ s₂ s₃ s₄⟩

end Q5Bounds.Frontend.SetProof.Row.Rejection.Probe.One.Counter.Sub
end
