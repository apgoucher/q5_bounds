import Q5Bounds.Q5.Lower.Frontend.CodeSiteTagSchemeRunner
import Q5Bounds.Q5.Lower.Frontend.CodeSiteTagInterpret
import Q5Bounds.Q5.Lower.Frontend.CodeRowTrailCloseClause

/-! # Independent finite deductions for the two variable schemas

The first four clauses check transfer of an open formula at arbitrary
binder depth. The last three certify sentences for every assignment.
Quantification over the decoder's numbers takes place inside the
deduction. Only the choice between the two shifts is external.
-/
noncomputable section
namespace Q5Bounds.Frontend.SetProof.Prepared.Tag.Scheme
open Q5Bounds.Q5.Lower
open LaverWA0 VonNeumannArithmetic
open CodeInduction Row Row.Rejection
open GraphKit (depth depth_and depth_ex depth_rename)
open Strong (Pf K fit pad carry get extra ap)
open SetArithmetic (rename)
open Row.MP (sat satMap satDepth)
open Source.Forcing.Arithmetic.Test (pairF numeralF tagged)
open Source.Forcing.Decoder (four four_map)
open MP.Witness.Reach (Base)
open Probe.Logic.Special.Alignment (bound boundMap boundSize same sameMap sameSize
  payload payloadMap payloadSize tagSmall index indexMap indexSize Address)
open private Line.rename_and Line.rename_ex Line.rename_number Line.rename_pair
  Line.rename_num Line.rename_comp from Q5Bounds.Q5.Lower.Frontend.CodeLineTheory
variable {n m d e : Nat} {Γ : List (HF.Formula n)} {Δ : List (HF.Formula m)}
    {f : Fin n → Fin m} {P Q : HF.Formula n}
    {U D T s t i j h x y a b z r w p q u v l M : Fin n} {k form : Bool}

open Trail (Fits Stage Small)
open MatrixEval.RejectPath
open MatrixEval.RejectPath.TheoryCode (eqAt memAt allAt sepAt collAt)
open MatrixEval (E op)
open MatrixEval.Coding (pair)
open Search.Reflection.Operation.Forward.Joint (adjoinF)
variable {G : HF.Formula 1} {Λ : List (HF.Formula 0)} {S : Fin 6 → Fin n}
    {L R c : Fin n}

def testBody (k : Nat) (h : E) := MatrixEval.Table.row 0 (pair (.lit k) (pair (.var 15) h))
def guardBody (x : E) : MatrixEval.P := .lt (MatrixEval.Table.plus (MatrixEval.Table.plus (.var 15) (.var 16)) x) (.var 14)
def writeBody (k : Nat) (x y : E) : MatrixEval.P :=
  .imp (guardBody x) (.imp (guardBody y) (testBody k (.var 16) x y))

def baseTest (k : Nat) := writeBody k (.lit 0) (.lit 0)
def atomsTest (k : Nat) : MatrixEval.P :=
  let slot := TheoryCode.slots (.var 15) (.lit k) (.var 16)
  .imp (slot (.var 17) (.var 18)) (.imp (slot (.var 19) (.var 20))
    (.both (writeBody k (eqAt (.var 17) (.var 19)) (eqAt (.var 18) (.var 20)))
      (writeBody k (memAt (.var 17) (.var 19)) (memAt (.var 18) (.var 20)))))
def binaryTest (k : Nat) : MatrixEval.P :=
  .imp (testBody k (.var 16) (.var 17) (.var 18))
    (.imp (testBody k (.var 16) (.var 19) (.var 20))
      (writeBody k (op 7 (.var 17) (.var 19)) (op 7 (.var 18) (.var 20))))
def quantTest (k : Nat) : MatrixEval.P :=
  .imp (testBody k (MatrixEval.Table.plus (.var 16) (.lit 1)) (.var 17) (.var 18))
    (writeBody k (allAt (.var 17)) (allAt (.var 18)))
def grammar (k : Nat) : MatrixEval.P :=
  .both (baseTest k) (.both (atomsTest k) (.both (binaryTest k) (quantTest k)))

def testAxiom (h x : E) := MatrixEval.Table.row 1 h x (.lit 0)
def writeAxiom (x : E) : MatrixEval.P :=
  .imp (.lt (MatrixEval.Table.plus (.var 15) x) (.var 14)) (testAxiom (.var 15) x)

def sepTest : MatrixEval.P :=
  .imp (testBody 0 (.lit 0) (.var 16) (.var 16)) (writeAxiom (sepAt (.var 16)))
def collTest : MatrixEval.P :=
  .imp (testBody 1 (.lit 0) (.var 16) (.var 17)) (writeAxiom (collAt (.var 16) (.var 17)))
def closeTest : MatrixEval.P :=
  .imp (testAxiom (MatrixEval.Table.plus (.var 15) (.lit 1)) (.var 16)) (writeAxiom (allAt (.var 16)))

def Branch (G : HF.Formula 1) (Λ : List (HF.Formula 0)) (p : Nat → MatrixEval.P) : Prop :=
  ∀ {n : Nat} {Γ : List (HF.Formula n)} {S : Fin 6 → Fin n}
    {L r R l M c v : Fin n}, Active Γ G Λ S L r R l M c v →
    ∀ ρ : Fin 12 → Fin n, Probe.Logic.stage.Limit ρ L → ∀ k : Bool,
    Stage.Test Γ runner (slots ρ r l c M) L (p (if k then 1 else 0)) (2^241)

def Clause (G : HF.Formula 1) (Λ : List (HF.Formula 0)) (p : MatrixEval.P) : Prop :=
  ∀ {n : Nat} {Γ : List (HF.Formula n)} {S : Fin 6 → Fin n}
    {L r R l M c v : Fin n}, Active Γ G Λ S L r R l M c v →
    ∀ ρ : Fin 12 → Fin n, Probe.Logic.stage.Limit ρ L →
    ∀ {m : Nat} {Δ : List (HF.Formula m)} {g : Fin n → Fin m},
    Force.extend g Γ Δ → ∀ x y z,
    Small Δ (g L) x 0 → Small Δ (g L) y 0 → Small Δ (g L) z 0 →
    Fits Δ (((runner.push 15).two 16 17).view
      (Stage.args2 (Fin.cases x (g ∘ slots ρ r l c M)) y z) p) (2^241)

structure Rules (G : HF.Formula 1) (Λ : List (HF.Formula 0)) : Prop where
  bottom : Branch G Λ baseTest
  atoms : Branch G Λ atomsTest
  binary : Branch G Λ binaryTest
  quant : Branch G Λ quantTest
  sep : Clause G Λ sepTest
  collect : Clause G Λ collTest
  close : Clause G Λ closeTest

private theorem grammarChecks (hyp : Rules G Λ)
    (a : Active Γ G Λ S L r R l M c v) (ρ : Fin 12 → Fin n)
    (lim : Probe.Logic.stage.Limit ρ L) (k : Bool) :
    Fits Γ (runner.view (slots ρ r l c M) (TheoryCode.rules (if k then 1 else 0))) (2^241+120) := by
  have b : Stage.Test Γ runner (slots ρ r l c M) L (grammar (if k then 1 else 0)) (2^241+72) :=
    Stage.Test.both (hyp.bottom a ρ lim k) (Stage.Test.both (hyp.atoms a ρ lim k)
      (Stage.Test.both (hyp.binary a ρ lim k) (hyp.quant a ρ lim k)))
  have li : runner.Limit (slots ρ r l c M) L := (((lim.push r 14).push l 2).push c 3).push M 4
  exact Stage.sixChecks (p:=grammar (if k then 1 else 0)) li b

private theorem closeChecks (hyp : Rules G Λ)
    (a : Active Γ G Λ S L r R l M c v) (ρ : Fin 12 → Fin n)
    (lim : Probe.Logic.stage.Limit ρ L) :
    Fits Γ (runner.view (slots ρ r l c M) TheoryCode.closeRules) (2^241+72) := by
  have li : runner.Limit (slots ρ r l c M) L := (((lim.push r 14).push l 2).push c 3).push M 4
  let p : MatrixEval.P := .both sepTest (.both collTest closeTest)
  refine Stage.bounded (j:=15) (p:=.all 16 (.all 17 p)) (d:=2^241+64) li ?_
  intro m Δ g e x hx
  refine Stage.twice (i:=16) (j:=17) (p:=p) (d:=2^241+48) ((li.map g).push x 15) ?_
  intro l' Ξ h b y z hy hz
  have f := Force.comp e b
  have w : h ∘ Fin.cases x (g ∘ slots ρ r l c M) =
      Fin.cases (h x) ((h ∘ g) ∘ slots ρ r l c M) := funext (Fin.cases rfl fun _ => rfl)
  rw [w]
  exact Stage.both (hyp.sep a ρ lim f (h x) y z (hx.map b) hy hz)
    (Stage.both (hyp.collect a ρ lim f (h x) y z (hx.map b) hy hz)
      (hyp.close a ρ lim f (h x) y z (hx.map b) hy hz))

theorem Rules.checks (hyp : Rules G Λ) : Checks G Λ := by
  intro n Γ S L r R l M c v a ρ lim
  exact (Stage.both (grammarChecks hyp a ρ lim false)
    (Stage.both (grammarChecks hyp a ρ lim true) (closeChecks hyp a ρ lim))).pad (by decide)

theorem Rules.theory (hyp : Rules G Λ) {Ω : List (HF.Formula 1)}
    (inc : ∀ u ∈ Parse.extras, u ∈ Ω) (laws : ∀ u ∈ Λ, closedAtInput u ∈ Ω)
    (small : depth G ≤ 2^245) (k : Available G Λ) (p : adjoinF ∈ Λ)
    (h₁ : RawSeparate.sepF Probe.Logic.Finite.multipleTest ∈ Λ)
    (h₂ : RawSeparate.sepF Probe.Logic.Finite.productTest ∈ Λ)
    (h₃ : RawSeparate.sepF code ∈ Λ) :
    Pf (history (HistoryAgreement.background Ω) G)
      (rename (SetArithmetic.two 0 1) Line.theoryF) stageCost :=
  Prepared.Tag.theory inc laws small k p (finish hyp.checks h₁ h₂ h₃)

end Q5Bounds.Frontend.SetProof.Prepared.Tag.Scheme
end
