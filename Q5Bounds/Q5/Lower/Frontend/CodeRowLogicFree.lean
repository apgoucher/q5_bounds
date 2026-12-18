import Q5Bounds.Q5.Lower.Frontend.CodeRowLogicRowAt
import Q5Bounds.Q5.Lower.Frontend.CodeRowLogicReflBase
import Q5Bounds.Q5.Lower.Frontend.CodeRowTermTransfer
import Q5Bounds.Q5.Lower.Frontend.CodeRowShiftTagged
import Q5Bounds.Q5.Lower.Frontend.CodeRowUnaryLookupFree

/-! # A stack push leaves the free variables alone

The assignment changes, but every code tagged 1 follows the tail.
The defining equation of the same term table at the two stacks then
gives the value comparison, even in the default case.
-/
noncomputable section
namespace Q5Bounds.Frontend.SetProof.Row.Rejection.Probe.Logic.Vac
open Q5Bounds.Q5.Lower
open LaverWA0 VonNeumannArithmetic
open CodeInduction
open Source.Forcing.Arithmetic.Test (pairF numeralF)
open MatrixEval.RejectPath (Pattern)
open MP.Witness.Reach (Base)
open Strong (Pf pad fit get extra carry)
open SetArithmetic (rename)
open GraphKit (depth depth_and)
open HistoryAgreement.Graph (Ground)
open MP (sat satDepth)
open Recognize (site)
open Propositional (law)
variable {n m d k : Nat} {Γ : List (HF.Formula n)} {Δ : List (HF.Formula m)}
    {U D x y t z a b c σ : Fin n}
    {ps : List (HF.Formula 5)} {f : Fin 17 → Fin n} {g : Fin n → Fin m}

open Source.Forcing.Arithmetic.Test (tagged)
open SetArithmetic (two)
open GraphKit (depth_ex)
open Search.Reflection.Operation.Forward.Joint (adjoinF)
open Unary.Alignment (equalAt equalMap equalSize withTagOne)
open DecoderArithmetic (Build done)
open private Line.rename_and Line.rename_comp Line.rename_ex
  Line.rename_num Line.rename_pair from Q5Bounds.Q5.Lower.Frontend.CodeLineTheory

variable {T τ i h : Fin n}

def FreeTail : Prop :=
  ∀ {n : Nat} {Γ : List (HF.Formula n)} {U h t s i a : Fin n},
    Base Γ → Ground Γ U → Pf Γ (ordered h t s) 24 →
    Order.closed n adjoinF ∈ Γ → Pf Γ (number i) 0 → Pf Γ (tagged 1 a i) 0 →
    Term.SameLookup Γ s t a a

private def atIndex (T τ σ i : Fin n) :=
  ex (andF (tagged 1 0 i.succ) (equalAt T.succ τ.succ σ.succ 0 0))

private theorem tagMap (g : Fin n → Fin m) (a i : Fin n) :
    rename g (tagged 1 a i) = tagged 1 (g a) (g i) := by
  rw [tagged,Line.rename_ex,Line.rename_and,Line.rename_num,Line.rename_pair]
  rfl

private theorem indexMap (g : Fin n → Fin m) :
    rename g (atIndex T τ σ i) = atIndex (g T) (g τ) (g σ) (g i) := by
  rw [atIndex,Line.rename_ex,Line.rename_and,tagMap,equalMap]
  rfl

private theorem size (T τ σ i : Fin n) : depth (atIndex T τ σ i) ≤ 1000 := by
  have := MP.Tag.tagSize (k:=1) (by decide) (0 : Fin (n+1)) i.succ
  rw [atIndex,depth_ex,depth_and,equalSize]
  omega

private theorem putIndex (tag : Pf Γ (tagged 1 a i) 0)
    (eq : Pf Γ (equalAt T τ σ a a) (2^231)) :
    Pf Γ (atIndex T τ σ i) (2^231+36) := by
  have b : Build Γ (atIndex T τ σ i) Strong.K (2^231+36) := by
    unfold atIndex
    apply Build.one a
    rw [Line.rename_and,tagMap,equalMap]
    exact (done tag).and (done eq)
  exact b (fit ((size ..).trans (by decide)))

private theorem eachIndex (rule : FreeTail) (A : Base Γ) (G : Ground Γ U)
    (paid : Order.closed n adjoinF ∈ Γ)
    (terms : Pf Γ (rename (two U T) Line.termsF) 8192)
    (l : Pf Γ (.mem τ U) 8192) (r : Pf Γ (.mem σ U) 8192)
    (o : Pf Γ (ordered h σ τ) 24) (ni : Pf Γ (number i) 0) :
    Pf Γ (atIndex T τ σ i) (2^231+10036) := by
  refine withTagOne (d:=2^231+36) A (pad ni (by decide)) ((size ..).trans (by decide)) ?_
  intro m Δ g e a na tag
  have u := carry e o
  rw [Order.renameOrdered] at u
  have q := carry e terms
  rw [Line.rename_comp,SetArithmetic.two_map] at q
  have same : Term.SameLookup Δ (g τ) (g σ) a a := rule (A.map e) (G.map e) u (DecoderArithmetic.Values.closedMap e paid)
    (MP.numMap e ni) tag
  have eq := Term.transferRaw (A.map e) (G.map e) q (carry e l) (carry e r)
    (pad na (by decide)) (pad na (by decide)) tag tag (by decide) (by decide) same
  rw [indexMap]
  exact putIndex tag eq

theorem explicitTail : FreeTail := by
  intro n Γ U h t s i a A G o paid ni tag
  exact Unary.Lookup.freeTail A G o paid ni tag

end Q5Bounds.Frontend.SetProof.Row.Rejection.Probe.Logic.Vac
end
