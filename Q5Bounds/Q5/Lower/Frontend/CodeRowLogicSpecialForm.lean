import Q5Bounds.Q5.Lower.Frontend.CodeRowLogicSpecialAsk

/-! # The formula query for both quantifier rules -/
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
open private pat label from Q5Bounds.Q5.Lower.Frontend.CodeRowLogicSpecialAsk
theorem askForm (A : Base Γ) (hj : j = 20 ∨ j = 23)
    (tag : Pf Γ (numeralF (f 5) j) 0) (nt : AddSeed.Pf Γ (number (f 5)) 0)
    (nv : AddSeed.Pf Γ (number (f 4)) 0) (np : AddSeed.Pf Γ (number (f 10)) 48)
    (no : AddSeed.Pf Γ (number o) 0) (lit : AddSeed.Pf Γ (numeralF o 1) 0)
    (s : Spine Γ j (f 10) x y t r l' u) :
    Fits Γ (queryStage.view (querySlots f L Z l D M c (f 4) o x y o o o o)
      Inst.ask) (2^231) := by
  let σ := querySlots f L Z l D M c (f 4) o x y o o o o
  have kind : Fits Γ (queryStage.view σ (.eq (.var 22) (.lit 1))) (2^230) :=
    kindAt A (by decide) no.arithmetic lit.arithmetic
  have test : Fits Γ (queryStage.view σ (.eq (.var 7) (.lit j))) (2^230) :=
    label A (by omega) tag nt
  have copy : Fits Γ (queryStage.view σ (.eq (.var 12) (.var 8))) (2^230) :=
    Equal.same (σ:=σ) (j:=12) (k:=8) A ⟨.there (.there (.there (.there (.there (.there (.there (.here))))))),rfl,rfl⟩ ⟨.there (.there (.there (.there (.there (.there (.there (.there (.there (.there (.here)))))))))),rfl,rfl⟩ nv.arithmetic
  rcases hj with rfl|rfl
  · have root : Tree Γ queryStage.slots σ queryStage.reg (pat 20) (f 10) 3 :=
      .node (x:=t) (y:=r) (AddSeed.pad np (by decide)) s.outer.eq
        (.lit (AddSeed.pad s.outer.left (by decide)) (by decide) s.tag)
        (.node (x:=l') (y:=y) (AddSeed.pad s.outer.right (by decide)) s.mid.eq
          (.node (x:=u) (y:=x) (AddSeed.pad s.mid.left (by decide)) s.inner.eq
            (.lit (AddSeed.pad s.inner.left (by decide)) (by decide) s.binder)
            (.reg ⟨.there (.there (.there (.there (.there (.here))))),rfl,rfl⟩ (AddSeed.pad s.inner.right (by decide))))
          (.reg ⟨.there (.there (.there (.there (.here)))),rfl,rfl⟩ (AddSeed.pad s.mid.right (by decide))))
    have val := Tree.checkVar (x:=f 10) (f:=σ) (t:=queryStage) (j:=10) A ⟨.there (.there (.there (.there (.there (.there (.there (.there (.here)))))))),rfl,rfl⟩
      (AddSeed.pad np (by decide)) root (by decide)
    have choose := Stage.left (.both (.eq (.var 7) (.lit 23)) (.eq (.var 10) (pat 23))) (Stage.both test val)
    have body := Stage.both kind (Stage.both copy choose)
    exact (Stage.right (Equal.front Inst.ask) (Stage.right (Equal.front (Equal.tail Inst.ask))
      (Stage.left (Equal.tail (Equal.tail (Equal.tail Inst.ask))) body))).pad (by decide)
  · have root : Tree Γ queryStage.slots σ queryStage.reg (pat 23) (f 10) 3 :=
      .node (x:=t) (y:=r) (AddSeed.pad np (by decide)) s.outer.eq
        (.lit (AddSeed.pad s.outer.left (by decide)) (by decide) s.tag)
        (.node (x:=y) (y:=l') (AddSeed.pad s.outer.right (by decide)) s.mid.eq
          (.reg ⟨.there (.there (.there (.there (.here)))),rfl,rfl⟩ (AddSeed.pad s.mid.left (by decide)))
          (.node (x:=u) (y:=x) (AddSeed.pad s.mid.right (by decide)) s.inner.eq
            (.lit (AddSeed.pad s.inner.left (by decide)) (by decide) s.binder)
            (.reg ⟨.there (.there (.there (.there (.there (.here))))),rfl,rfl⟩ (AddSeed.pad s.inner.right (by decide)))))
    have val := Tree.checkVar (x:=f 10) (f:=σ) (t:=queryStage) (j:=10) A ⟨.there (.there (.there (.there (.there (.there (.there (.there (.here)))))))),rfl,rfl⟩
      (AddSeed.pad np (by decide)) root (by decide)
    have choose := Stage.right (.both (.eq (.var 7) (.lit 20)) (.eq (.var 10) (pat 20))) (Stage.both test val)
    have body := Stage.both kind (Stage.both copy choose)
    exact (Stage.right (Equal.front Inst.ask) (Stage.right (Equal.front (Equal.tail Inst.ask))
      (Stage.left (Equal.tail (Equal.tail (Equal.tail Inst.ask))) body))).pad (by decide)

end Q5Bounds.Frontend.SetProof.Row.Rejection.Probe.Logic.Special
end
