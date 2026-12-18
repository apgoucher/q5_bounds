import Q5Bounds.Q5.Lower.Frontend.CodeRowLogicReflAsk
import Q5Bounds.Q5.Lower.Frontend.CodeRowLogicReflRequest

/-! # Requesting the original formula at substitution depth zero

The first alternative in the substitution scanner applies to every
logical tag. Both operands of this comparison are the given formula
code. The index zero lies below the search limit because the limit
already contains the label of the line.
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

open Trail (Fits Stage Small)
open Calc (Tree)
open MatrixEval.RejectPath
open Special (Query queryStage querySlots)
open private Equal.tail Equal.same from Q5Bounds.Q5.Lower.Frontend.CodeRowLogicReflAsk
open DecoderArithmetic
variable {L Z l M c o : Fin n}

private theorem zeroSmall (A : Base Γ)
    (nl : AddSeed.Pf Γ (number L) 0) (nz : AddSeed.Pf Γ (number z) 0)
    (ez : AddSeed.Pf Γ (empty z) 0)
    (nt : AddSeed.Pf Γ (number t) 0) (mark : AddSeed.Pf Γ (.mem t L) 0) :
    Small Γ L z (2^230) := by
  let P := plus t z t
  have w := Unpair.sumZero A.facts.data.basis.env (AddSeed.pad nt (by decide))
    (AddSeed.pad ez (by decide))
  have B := (A.map (Force.addContext Γ P)).facts
  have b := Commutative.secondSum (x:=t) (y:=z) (z:=t) B.data B.compare B.left
    B.addInd B.ind B.difference (AddSeed.get List.mem_cons_self)
  have r := MP.Strict.weakStrict A.facts (AddSeed.pad nt (by decide)) (AddSeed.pad nl (by decide))
    (b.inlineProof w) mark
  exact smallOf A nl nz.arithmetic r (by decide)

private theorem ask (A : Base Γ)
    (np : AddSeed.Pf Γ (number (f 10)) 48)
    (nz : AddSeed.Pf Γ (number z) 0) (ez : AddSeed.Pf Γ (empty z) 0)
    (no : AddSeed.Pf Γ (number o) 0) (lit : AddSeed.Pf Γ (numeralF o 1) 0) :
    Fits Γ (queryStage.view (querySlots f L Z l D M c z o (f 10) (f 10) o o o o)
      Inst.ask) (2^231) := by
  let s := querySlots f L Z l D M c z o (f 10) (f 10) o o o o
  have kind : Fits Γ (queryStage.view s (.eq (.var 22) (.lit 1))) (2^230) :=
    Special.kindAt A (by decide) no.arithmetic lit.arithmetic
  have e : AddSeed.Pf Γ (numeralF z 0) 24 := by rw [numeralF];exact ez.arithmetic
  have zero : Fits Γ (queryStage.view s (.eq (.var 12) (.lit 0))) (2^230) :=
    Tree.checkVar (t:=queryStage) (j:=12) (k:=0) A
      ⟨.there (.there (.there (.there (.there (.there (.there .here)))))),rfl,rfl⟩
      nz.arithmetic (.lit nz.arithmetic (by decide) e) (by decide)
  have code : ∃ i, queryStage.reg 10 = .bvar i ∧ s (queryStage.slots.bound i) = f 10 :=
    ⟨.there (.there (.there (.there (.there (.there (.there (.there .here))))))),rfl,rfl⟩
  have a := Equal.same (j:=13) A
    ⟨.there (.there (.there (.there (.there .here)))),rfl,rfl⟩ code np
  have b := Equal.same (j:=21) A
    ⟨.there (.there (.there (.there .here))),rfl,rfl⟩ code np
  exact (Stage.left (Equal.tail Inst.ask)
    (Stage.both kind (Stage.both zero (Stage.both a b)))).pad (by decide)

theorem wholeQuery (lo : 1 ≤ k) (hi : k ≤ 31)
    (tag : Pf Γ (numeralF (f 5) k) 0) (nz : Pf Γ (number z) 0)
    (ez : Pf Γ (empty z) 0) : Query Γ f 1 z (f 10) (f 10) := by
  refine ⟨by decide, ⟨k,lo,hi,tag⟩,?_⟩
  intro m Δ g e A L Z l D M c o b line head no lit so
  have n : AddSeed.Pf Δ (number (g z)) 0 := (MP.numMap e nz).arithmetic
  have a : AddSeed.Pf Δ (empty (g z)) 0 := (carry e ez).arithmetic
  have sz := zeroSmall A b.nl n a line.label b.label
  have bound := (head.below A b.nl line.head.arithmetic b.head).2
  have s := smallOf A b.nl head.right bound (by decide)
  exact ⟨o,o,o,o,⟨sz,so,s,s,so,so,so,so⟩,
    ask (f:=g ∘ f) A head.right n a no lit⟩

end Q5Bounds.Frontend.SetProof.Row.Rejection.Probe.Logic.Vac
end
