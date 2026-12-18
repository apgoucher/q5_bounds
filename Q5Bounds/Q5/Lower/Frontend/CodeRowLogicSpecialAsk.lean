import Q5Bounds.Q5.Lower.Frontend.CodeRowLogicReflAsk

/-! # Both bounded requests for specialisation and existential introduction -/
noncomputable section
namespace Q5Bounds.Frontend.SetProof.Row.Rejection.Probe.Logic.Special
open Q5Bounds.Q5.Lower
open Q5Bounds.Choice.SetForcing.Certificate (tripleF)
open LaverWA0 VonNeumannArithmetic
open CodeInduction
open SetArithmetic (rename)
open GraphKit (depth depth_and depth_ex depth_rename)
open Strong (Pf pad get ap extra fit room carry)
open HistoryAgreement.Graph (Ground)
open DecoderArithmetic (Build done)
open Source.Forcing.Arithmetic.Test (numeralF)
open Children (up bindSlots)
open MP (sat satDepth satMap)
open Recognize (site)
open MatrixEval.RejectPath (Pattern)
open private Line.rename_ex Line.rename_and Line.rename_comp
  from Q5Bounds.Q5.Lower.Frontend.CodeLineTheory
variable {n m d j : Nat} {Γ : List (HF.Formula n)}
  {U D T σ τ x y a l v : Fin n} {f : Fin 17 → Fin n}
open MatrixEval (P E)
open MatrixEval.RejectPath
open MP.Witness.Reach (Base)
open Trail (Fits Stage Small)
open Calc (Tree)
variable {L Z l' M c t r u o : Fin n}
variable {b z w : Fin n}

open private Equal.front Equal.tail Equal.same from Q5Bounds.Q5.Lower.Frontend.CodeRowLogicReflAsk

private theorem label (A : Base Γ) (sj : j ≤ 31)
    (tag : Pf Γ (numeralF (f 5) j) 0) (nt : AddSeed.Pf Γ (number (f 5)) 0) :
    Fits Γ (queryStage.view (querySlots f L Z l D M c t o x y a b z w)
      (.eq (.var 7) (.lit j))) (2^230) :=
  Tree.checkVar (t:=queryStage) (j:=7) (k:=0) A ⟨.there (.there (.there (.there (.there (.there (.there (.there (.there (.there (.there (.here))))))))))),rfl,rfl⟩
    (AddSeed.pad nt (by decide)) (.lit (AddSeed.pad nt (by decide)) sj tag.arithmetic) (by decide)

private def pat (j : Nat) : E :=
  let p : E → E → E := E.bin .pair
  p (.lit 7) (if j = 20 then p (p (.lit 9) (.var 13)) (.var 21)
    else p (.var 21) (p (.lit 10) (.var 13)))

theorem askTerm (A : Base Γ) (hj : j = 20 ∨ j = 23)
    (tag : Pf Γ (numeralF (f 5) j) 0) (nt : AddSeed.Pf Γ (number (f 5)) 0)
    (nv : AddSeed.Pf Γ (number (f 4)) 0)
    (no : AddSeed.Pf Γ (number o) 0) (lit : AddSeed.Pf Γ (numeralF o 0) 0) :
    Fits Γ (queryStage.view (querySlots f L Z l D M c o o (f 4) (f 4) o o o o)
      Inst.ask) (2^231) := by
  let σ := querySlots f L Z l D M c o o (f 4) (f 4) o o o o
  have tag' : Fits Γ (queryStage.view σ (.eq (.var 7) (.lit j))) (2^230) :=
    label A (by omega) tag nt
  have test : Fits Γ (queryStage.view σ
      (.either (.eq (.var 7) (.lit 20)) (.eq (.var 7) (.lit 23)))) (2^230+13) := by
    rcases hj with rfl|rfl
    · exact Stage.left _ tag'
    · exact (Stage.right _ tag').pad (by decide)
  have kind : Fits Γ (queryStage.view σ (.eq (.var 22) (.lit 0))) (2^230) :=
    kindAt A (by decide) no.arithmetic lit.arithmetic
  have zero : Fits Γ (queryStage.view σ (.eq (.var 12) (.lit 0))) (2^230) :=
    Tree.checkVar (t:=queryStage) (j:=12) (k:=0) A ⟨.there (.there (.there (.there (.there (.there (.there (.here))))))),rfl,rfl⟩
      (AddSeed.pad no (by decide)) (.lit (AddSeed.pad no (by decide)) (by decide) lit.arithmetic) (by decide)
  have u : ∃ i, queryStage.reg 8 = .bvar i ∧ σ (queryStage.slots.bound i) = f 4 := ⟨.there (.there (.there (.there (.there (.there (.there (.there (.there (.there (.here)))))))))),rfl,rfl⟩
  have inc := Stage.both (Equal.same (σ:=σ) (j:=13) (k:=8) A ⟨.there (.there (.there (.there (.there (.here))))),rfl,rfl⟩ u nv.arithmetic)
    (Equal.same (σ:=σ) (j:=21) (k:=8) A ⟨.there (.there (.there (.there (.here)))),rfl,rfl⟩ u nv.arithmetic)
  have body := Stage.both test (Stage.both kind (Stage.both zero inc))
  exact (Stage.right (Equal.front Inst.ask) (Stage.left (Equal.tail (Equal.tail Inst.ask)) body)).pad (by decide)

end Q5Bounds.Frontend.SetProof.Row.Rejection.Probe.Logic.Special
end
