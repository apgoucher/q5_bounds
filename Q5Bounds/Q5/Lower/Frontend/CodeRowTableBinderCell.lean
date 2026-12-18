import Q5Bounds.Q5.Lower.Frontend.CodeRowSubstQuant
import Q5Bounds.Q5.Lower.Frontend.CodeRowTableBinderMode
import Q5Bounds.Q5.Lower.Frontend.CodeRowLogicVacSteps
import Q5Bounds.Q5.Lower.Frontend.CodeRowShiftQuant

/-! # A quantifier introduction in the semantic comparison table

The filtered table also requires a proof that the output lies outside
the excluded implication rows. Both quantifier opcodes differ from
that of implication.
-/
noncomputable section
namespace Q5Bounds.Frontend.SetProof.Row.Rejection.Probe.Logic.Special.Counter
open Q5Bounds.Q5.Lower
open LaverWA0 VonNeumannArithmetic
open YesMetaZFC.Logic FirstOrder
open Item1SchemaChallenge (sig)
open CodeInduction
open MatrixEval (P E)
open MatrixEval.Table (row plus)
open MatrixEval.Coding (pair)
open MP.Witness.Reach (Base)
open Trail (Stage Fits)
open Calc (Tree avoids)
open Strong (Pf pad)
open HistoryAgreement.Graph (Ground)
open Alignment (Directory)
open Row.Unary.Alignment.Finite (Compressed)
open Source.Forcing.Arithmetic.Test (pairF numeralF)
open SetArithmetic (rename)
open GraphKit (depth depth_rename)
open private Line.rename_comp from Q5Bounds.Q5.Lower.Frontend.CodeLineTheory
variable {B : SortContext sig} {n m j op d e : Nat} {Γ : List (HF.Formula n)}
  {t : Stage B m} {f : Fin m → Fin n} {L R a b x y z : Fin n}
  {α β γ : E} {p q : P}
  {u : Nat} {Δ : List (HF.Formula u)} {g : Fin n → Fin u}
variable {U T D N l M c v h i : Fin n}

open Recognize (site)
open Strong (ap get carry extra)
variable {ρ : Fin 17 → Fin n} {form : Bool} {w r : Fin n}

open DecoderArithmetic.Values (num)
variable {μ : Mode n}

variable {k K H : Fin n}

def Mode.binderPrice (μ : Mode n) :=
  match μ with
  | .subst .. | .one .. => 2^236 + 300000
  | .inst .. => 2^232 + 300000

@[simp] theorem Mode.binderPrice_lift (g : Fin n → Fin u) (μ : Mode n) :
    (μ.lift g).binderPrice = μ.binderPrice := by
  cases μ <;> rfl

theorem Live.binderCell (run : Live Γ t f ρ μ z) (stable : μ.Stable Γ ρ)
    (step : Pf Γ (successor z w) 0) (tag : Pf Γ (numeralF k op) 0)
    (hk : op = 9 ∨ op = 10)
    (nk : Pf Γ (number k) 512) (na : Pf Γ (number a) 512) (nx : Pf Γ (number x) 512)
    (nb : Pf Γ (number b) 512) (ny : Pf Γ (number y) 512)
    (left : Pf Γ (pairF k a b) 0) (right : Pf Γ (pairF k x y) 0)
    (child : Pf Γ (μ.cell ρ true w a x) 0) :
    Pf Γ (μ.cell ρ true z b y) μ.binderPrice := by
  have A := run.base
  have G := run.ground
  have terms := Refl.terms run.scope
  have nz : Pf Γ (number z) 512 := run.pos.numeric.enlarge (by decide) le_rfl
  cases μ with
  | subst N V =>
    have u := Row.Unary.Subst.stepQuant (N:=N) (v:=V)
      (D:=ρ (site 3)) (d:=0) hk A G run.paid.adjoin terms nz step
      nb nk na tag left ny nk nx tag right child
    exact pad u (by change _ ≤ 2^236+300000; decide)
  | one head N =>
    have u := Row.Unary.Alignment.scannedQuant (head:=head) (N:=N)
      (D:=ρ (site 3)) (d:=0) hk A G run.paid.adjoin terms nz step
      nb nk na tag left ny nk nx tag right child
    exact pad u (by change _ ≤ 2^236+300000; decide)
  | inst erase insert S P C =>
    have h : Pf Γ (Alignment.entry erase insert true
        (ρ (site 2)) (ρ (site 4)) (ρ (site 3)) S P C w a x) 0 := child
    have u := Alignment.stepQuant hk A G run.paid.adjoin
      (run.paid.tests _ List.mem_cons_self) terms stable nz step
      nb nk na tag left ny nk nx tag right (Alignment.entryRow h)
    cases erase
    · exact pad u (by change _ ≤ 2^232+300000; decide)
    obtain ⟨_,_,_,_,_,_,_,_,data⟩ := run.table
    obtain ⟨_,_,path⟩ := data
    have gone := path.noTag (z:=z) (b:=y) (contextAt run.scope) (by omega)
      (by omega) tag left
    have sm := Strong.fit ((Alignment.entrySize true insert true (ρ (site 2)) (ρ (site 4))
      (ρ (site 3)) S P C z b y).trans (by decide))
    exact pad (u.andI gone sm) (by change _ ≤ 2^232+300000; decide)

end Q5Bounds.Frontend.SetProof.Row.Rejection.Probe.Logic.Special.Counter
end
