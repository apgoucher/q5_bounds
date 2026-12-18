import Q5Bounds.Q5.Lower.Frontend.CodeRowReportSharedMP
import Q5Bounds.Q5.Lower.Frontend.CodeRowLimitedLabel

/-! # Atomic comparisons at the last stage of the MP test

Register numbers 9 through 15 are the seven numerical witnesses.
All operands in the header and payload comparisons have already been
read from the concrete pair graphs. For the right header the existing
mismatch proof excludes its proposed implication decomposition. -/

noncomputable section
namespace Q5Bounds.Frontend.SetProof.Row.Rejection.Probe
open Q5Bounds.Q5.Lower
open LaverWA0 VonNeumannArithmetic
open CodeInduction
open MatrixEval (P E)
open MatrixEval.Coding (pair)
open MatrixEval.RejectPath (badMP)
open Source.Forcing.Arithmetic.Test (numeralF)
open MP.Witness.Reach (Base)
open Trail (Fits Small Stage)
open Trail.Loaded (loaded tag)
open SetArithmetic (rename)
open GraphKit (depth depth_and depth_rename depth_ex)
variable {n m d e : Nat} {Γ : List (HF.Formula n)}
  {L Z X l D M i h k v U A J B p G q H r s : Fin n}

namespace Assembly

def stage := (((((((loaded.push 9).push 10).push 11).push 12).push 13).push 14).push 15)

def pushSeven (f : Fin 10 → Fin n) (U A J B p G q : Fin n) : Fin 17 → Fin n :=
  Fin.cases q (Fin.cases G (Fin.cases p (Fin.cases B (Fin.cases J (Fin.cases A (Fin.cases U f))))))

def slots (L Z X l D M i h k v U A J B p G q : Fin n) :=
  pushSeven (pack v k h i M D l L Z X) U A J B p G q

def header : P := .eq (.var 6) (pair (E.var 9) (.var 10))
def payload : P := .eq (.var 8)
  (pair (pair (pair (E.var 11) (.var 12)) (.var 13)) (pair (E.var 14) (.var 15)))
def sameIndex : P := .eq (.var 11) (.var 9)
def implication : P :=
  .eq (.var 14) (pair (E.var 9) (pair (E.lit 7) (pair (E.var 12) (.var 10))))

def checks := P.both header (.both payload (.neg (.both sameIndex implication)))

def seven (p : P) :=
  P.ex 9 (.ex 10 (.ex 11 (.ex 12 (.ex 13 (.ex 14 (.ex 15 p))))))

theorem mpShape : badMP = P.both (Trail.Loaded.tag 28) (seven checks) := rfl

end Assembly

structure MPAtoms : Prop where
  header : ∀ {n : Nat} {Γ : List (HF.Formula n)} {L Z X l D M i h k v U A J B p G q : Fin n},
    Base Γ → AddSeed.Pf Γ (number h) 0 → Parts Γ U A h →
      Fits Γ (Assembly.stage.view (Assembly.slots L Z X l D M i h k v U A J B p G q) Assembly.header) (2^237)
  payload : ∀ {n : Nat} {Γ : List (HF.Formula n)} {L Z X l D M i h k v U A J B p G q H r s : Fin n},
    Base Γ → AddSeed.Pf Γ (number v) 0 → Parts Γ r s v → Parts Γ H p r →
    Parts Γ J B H → Parts Γ G q s →
      Fits Γ (Assembly.stage.view (Assembly.slots L Z X l D M i h k v U A J B p G q) Assembly.payload) (2^237)
  reject : ∀ {n : Nat} {Γ : List (HF.Formula n)} {L Z X l D M i h k v U A J B p G q : Fin n},
    Base Γ → AddSeed.Pf Γ (number L) 0 → Limits Γ L U A J B p G q →
    MP.Witness.Mismatch.Failure Γ G B A →
      Fits Γ ((Assembly.stage.view (Assembly.slots L Z X l D M i h k v U A J B p G q)
        Assembly.implication).imp .bot) (2^237)

end Q5Bounds.Frontend.SetProof.Row.Rejection.Probe
end
