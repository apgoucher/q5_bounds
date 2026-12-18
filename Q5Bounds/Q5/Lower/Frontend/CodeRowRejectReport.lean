import Q5Bounds.Q5.Lower.Frontend.CodeRowRejectMap

/-! # Reusing a local report in the full compiled rejection formula -/
noncomputable section
namespace Q5Bounds.Frontend.SetProof.Row.Rejection
open Q5Bounds.Q5.Lower Q5Bounds.Theory
open YesMetaZFC.Logic FirstOrder
open LaverWA0 VonNeumannArithmetic
open CodeInduction
open Children (D)
open GraphKit (depth depth_and depth_rename)
open Item1SchemaChallenge (sig)
open Item1IntrinsicQuantified (N)
open MatrixEval (P Arg shift)
open MatrixEval.RejectPath
open SetArithmetic (Slots rename)
open private LaverWA0.SetArithmetic.noSlots from Q5Bounds.Theory.Arithmetic

variable {n d e : Nat} {p q r : P}

def compiled {B : SortContext sig} (s : Slots B [] n)
    (L : Arg B) (ρ : Nat → Arg B) (p : P) :=
  SetArithmetic.formula ArithmeticPath.canonical s (MatrixEval.Limited.compile L ρ p)

structure Expand (p q : P) (d : Nat) : Prop where
  run {B : SortContext sig} {n : Nat} (s : Slots B [] n) (L : Arg B) (ρ : Nat → Arg B) :
    Lift (compiled s L ρ p) (compiled s L ρ q) d

namespace Expand

theorem chain (a : Expand p q d) (b : Expand q r e) : Expand p r (d+e) :=
  ⟨fun s L ρ => (a.run s L ρ).chain (b.run s L ρ)⟩

theorem left (p q : P) : Expand p (.either p q) 13 :=
  ⟨fun s L ρ => Lift.left (compiled s L ρ p) (compiled s L ρ q)⟩

theorem right (p q : P) : Expand q (.either p q) 2 :=
  ⟨fun s L ρ => Lift.right (compiled s L ρ p) (compiled s L ρ q)⟩

theorem arrow (a : Expand p q d) (r : P) : Expand (.imp r p) (.imp r q) (d+3) :=
  ⟨fun s L ρ => (a.run s L ρ).arrow (compiled s L ρ r)⟩

theorem andL (a : Expand p q d) (r : P) : Expand (.both p r) (.both q r) (d+48) :=
  ⟨fun s L ρ => (a.run s L ρ).andL (compiled s L ρ r)⟩

theorem andR (a : Expand p q d) (r : P) : Expand (.both r p) (.both r q) (d+48) :=
  ⟨fun s L ρ => (a.run s L ρ).andR (compiled s L ρ r)⟩

theorem orL (a : Expand p q d) (r : P) : Expand (.either p r) (.either q r) (d+6) :=
  ⟨fun s L ρ => (a.run s L ρ).orL (compiled s L ρ r)⟩

private def guard {B : SortContext sig} (s : Slots B [] n) (L : Arg B) :=
  SetArithmetic.formula ArithmeticPath.canonical s.bind
    (RawEndpoint.lt MatrixEval.Limited.top (shift L))

private def domain (n : Nat) : HF.Formula (n+1) :=
  rename (fun _ => 0) ArithmeticPath.canonical.domain

theorem exist (a : Expand p q d) (i : Nat) : Expand (.ex i p) (.ex i q) (d+156) := by
  constructor
  intro B n s L ρ
  have h := a.run s.bind (shift L) (MatrixEval.Limited.assign ρ i)
  exact ((h.andR (guard s L)).andR (domain n)).exist

theorem universal (a : Expand p q d) (i : Nat) : Expand (.all i p) (.all i q) (d+12) := by
  constructor
  intro B n s L ρ
  have h := a.run s.bind (shift L) (MatrixEval.Limited.assign ρ i)
  exact ((h.arrow (guard s L)).arrow (domain n)).universal

theorem inStep (a : Expand p q d) : Expand (MatrixEval.RejectPath.step p) (MatrixEval.RejectPath.step q) (d+522) := by
  let shape : P := .eq (.var 5)
    (MatrixEval.Coding.pair (.var 6) (MatrixEval.Coding.pair (.var 7) (.var 8)))
  exact ((((a.orL child).andR shape).exist 8).exist 7).exist 6

theorem inReport (a : Expand p q d) : Expand (report p) (report q) (d+1053) := by
  let root : P := .ex 5 (.ex 6 (.both
    (.eq (.var 1) (MatrixEval.Coding.pair (.var 6) (.var 5))) (flag 5)))
  have h := ((a.inStep.arrow (flag 5)).universal 5).andL root
  exact ((h.exist 4).exist 3).exist 2

theorem search (a : Expand p q d) :
    Lift (Line.searchF p) (Line.searchF q) (d+216) := by
  have h := a.run LaverWA0.SetArithmetic.noSlots.bind.bind.bind
    MatrixEval.Limited.top MatrixEval.registers
  exact (((h.andR (number 0)).exist).andR (number 0)).exist

end Expand
theorem localTag : Expand badTag unannotated 39 := by
  have a : Expand badTag badRule 13 := Expand.left badTag (.either badMP badUnary)
  have b : Expand badRule badLine 13 := Expand.left badRule badLogic
  exact (a.chain b).chain (Expand.left badLine badVacuity)

theorem outer : Expand (report unannotated) MatrixEval.reject 67 := by
  have a : Expand (report unannotated) MatrixEval.RejectChecks.plain 2 :=
    Expand.right MatrixEval.RejectRoot.badRoot (report unannotated)
  have b : Expand MatrixEval.RejectChecks.plain Inst.combined 13 :=
    Expand.left MatrixEval.RejectChecks.plain (report Inst.bad)
  have c : Expand Inst.combined Unary.combined 13 :=
    Expand.left Inst.combined (report Unary.bad)
  have f : Expand Unary.combined Unary.full 13 :=
    Expand.left Unary.combined (report TheoryCode.bad)
  have g : Expand Unary.full MatrixEval.RejectRoot.Numeric.combined 13 :=
    Expand.left Unary.full MatrixEval.RejectRoot.Numeric.bad
  have h : Expand MatrixEval.RejectRoot.Numeric.combined MatrixEval.reject 13 :=
    Expand.left MatrixEval.RejectRoot.Numeric.combined MatrixEval.compareRoot
  exact ((((a.chain b).chain c).chain f).chain g).chain h

theorem searchSmall : depth (Line.searchF MatrixEval.reject) ≤ 2^245 := by
  have h := Line.acceptable_depth245
  rw [Line.acceptable,depth_and,depth] at h
  omega

def alarm (z : Fin n) := rename (fun _ => z) (Line.searchF (report badTag))

theorem promote {Γ : List (HF.Formula n)} {z : Fin n}
    (a : D Γ (alarm z) d) : D Γ (Recognize.rejectAt z) (d+1375) := by
  have h := (localTag.inReport.chain outer).search.reindex (fun _ => z)
  exact h.use a (by rw [depth_rename]; exact searchSmall)

end Q5Bounds.Frontend.SetProof.Row.Rejection
end
