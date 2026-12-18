import Q5Bounds.Q5.Lower.Frontend.CodeGroundOrder
import Q5Bounds.Q5.Lower.Frontend.CodePositiveMatrix

/-! # Numerical guards for the actual arguments of the bounded compiler

Substitute into the translated term by the bound substitution used
in CodeReadout.plug. Its guard is priced by the corresponding set
graph at any output slot. -/
noncomputable section
namespace Q5Bounds.Frontend.SetProof.GroundMatrix.Translation
open Q5Bounds.Q5.Lower
open LaverWA0 YesMetaZFC.Logic FirstOrder
open CutoffCompactness ScopeCalculus MoveLive
open Source (Deduction)
open CodeInduction
open Root (Num zero succ plus times)
open RawEventualStage (numeralLaw)
open RawAccessibleNames (guard)
open Proof
open Item1SchemaChallenge (sig)
open Item1IntrinsicQuantified (N)
open MatrixEval (Arg)
open SetArithmetic (Slots)
open GraphKit (depth depth_ex depth_and)
open VonNeumannArithmetic (ex andF)
open private Guards.applyLaw from Q5Bounds.Q5.Lower.Frontend.CodeGroundGuard
open private LaverWA0.SetArithmetic.Slots.up from Q5Bounds.Theory.Arithmetic
open private LaverWA0.NumericalEndpoint.term LaverWA0.NumericalEndpoint.var
  from Q5Bounds.Compiler.Calibration
variable {F : Ctx} {Γ : Assumptions F} {k d n : Nat} {B : SortContext sig}

abbrev S := ArithmeticPath.canonical
abbrev Sub (B : SortContext sig) (F : Ctx) := Actual (B.map NumericalEndpoint.liftKind) F

def atVar (σ : Sub B F) (i : Variable B N) : Num F :=
  σ (LaverWA0.NumericalEndpoint.var i)

def value (σ : Sub B F) (t : Arg B) : Num F :=
  (LaverWA0.NumericalEndpoint.term t).substituteMapped σ VariableSubstitution.empty

def numeric (σ : Sub B F) (p : MatrixEval.Limited.Form B) : Form F :=
  Source.Forcing.Realize.Critical.CodeReadout.plug (NumericalEndpoint.translate p) σ

def raw (s : Slots B [] n) (w : Fin n → Raw F) (p : MatrixEval.Limited.Form B) : Form F :=
  Line.read (SetArithmetic.formula S s p) w

private theorem zeroLaw :
    Deduction [] ((numeralLaw []).imp (Guards.I zero)) 256 192 := by
  have h := Calibrate.guard_zero (Γ:=[numeralLaw []]) .here
  apply h.intro.enlarge <;> decide +kernel

theorem zeroGuard (law : Ref Γ (numeralLaw F)) :
    Deduction Γ (Guards.I zero) 256 (194+Γ.length) := by
  let σ : Actual [] F := VariableSubstitution.empty
  have h := Guards.applyLaw _ zeroLaw law σ
  have e : inst (Guards.I (zero (F:=[]))) σ = Guards.I zero := subst_guard (nu zero) σ
  exact e ▸ h

variable {σ : Sub B F}

structure Guarded (Γ : Assumptions F) (σ : Sub B F) (k d : Nat) : Prop where
  room : 768 ≤ k
  length : Γ.length + 1024 ≤ d
  law : Nonempty (Ref Γ (numeralLaw F))
  slots : ∀ i, Deduction Γ (Guards.I (atVar σ i)) k d

theorem valueVar (σ : Sub B F) (i : Variable B N) :
    value σ (.bvar i) = atVar σ i := by
  rw [value,LaverWA0.NumericalEndpoint.term]; rfl

theorem valueZero (σ : Sub B F) : value σ (MatrixEval.Limited.numeral 0) = zero := by
  rw [MatrixEval.Limited.numeral,value,LaverWA0.NumericalEndpoint.term]; rfl

theorem valueSucc (σ : Sub B F) (a : Arg B) :
    value σ (MatrixEval.Limited.succ a) = succ (value σ a) := by
  rw [MatrixEval.Limited.succ,value,LaverWA0.NumericalEndpoint.term]; rfl

theorem valueAdd (σ : Sub B F) (a b : Arg B) :
    value σ (MatrixEval.Limited.plus a b) = plus (value σ a) (value σ b) := by
  rw [MatrixEval.Limited.plus,value,LaverWA0.NumericalEndpoint.term]; rfl

theorem valueMul (σ : Sub B F) (a b : Arg B) :
    value σ (MatrixEval.Limited.times a b) = times (value σ a) (value σ b) := by
  rw [MatrixEval.Limited.times,value,LaverWA0.NumericalEndpoint.term]; rfl

theorem Guarded.term {n : Nat} (h : Guarded Γ σ k d) (s : Slots B [] n) (z : Fin n) :
    (t : Arg B) → Deduction Γ (Guards.I (value σ t)) k (d + depth (SetArithmetic.graph S s z t))
  | .bvar i => by
    rw [valueVar]
    exact (h.slots i).enlarge le_rfl (Nat.le_add_right ..)
  | .fvar i => nomatch i
  | .app Item1SchemaChallenge.Func.zero .nil => by
    obtain ⟨law⟩ := h.law
    have r := h.room
    have l := h.length
    rw [value,LaverWA0.NumericalEndpoint.term]
    exact (zeroGuard law).enlarge (by omega) (by omega)
  | .app Item1SchemaChallenge.Func.succ (.cons a .nil) => by
    obtain ⟨law⟩ := h.law
    have r := h.room
    have l := h.length
    have u := (Guards.successor law (value σ a)).mp (Guarded.term h s.up 0 a)
    rw [value,LaverWA0.NumericalEndpoint.term,SetArithmetic.graph]
    change Deduction Γ (Guards.I (succ (value σ a))) k (d+depth (ex (andF _ _)))
    rw [depth_ex,depth_and]
    exact u.enlarge (by omega) (by omega)
  | .app Item1SchemaChallenge.Func.add (.cons a (.cons b .nil)) => by
    obtain ⟨law⟩ := h.law
    have r := h.room
    have l := h.length
    have u := ((Guards.add law (value σ a) (value σ b)).mp
      (Guarded.term h s.up.up 1 a)).mp (Guarded.term h s.up.up 0 b)
    rw [value,LaverWA0.NumericalEndpoint.term,SetArithmetic.graph]
    change Deduction Γ (Guards.I (plus (value σ a) (value σ b))) k
      (d+depth (ex (ex (andF _ (andF _ _)))))
    rw [depth_ex,depth_ex,depth_and,depth_and]
    exact u.enlarge (by omega) (by omega)
  | .app Item1SchemaChallenge.Func.mul (.cons a (.cons b .nil)) => by
    obtain ⟨law⟩ := h.law
    have r := h.room
    have l := h.length
    have u := ((Guards.mul law (value σ a) (value σ b)).mp
      (Guarded.term h s.up.up 1 a)).mp (Guarded.term h s.up.up 0 b)
    rw [value,LaverWA0.NumericalEndpoint.term,SetArithmetic.graph]
    change Deduction Γ (Guards.I (times (value σ a) (value σ b))) k
      (d+depth (ex (ex (andF _ (andF _ _)))))
    rw [depth_ex,depth_ex,depth_and,depth_and]
    exact u.enlarge (by omega) (by omega)
termination_by t => t.size
decreasing_by all_goals simp only [FirstOrder.Term.size, Arguments.size]; omega

end Q5Bounds.Frontend.SetProof.GroundMatrix.Translation
end
