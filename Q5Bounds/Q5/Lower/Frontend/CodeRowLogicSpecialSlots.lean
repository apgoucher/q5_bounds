import Q5Bounds.Q5.Lower.Frontend.CodeRowLogicSpecialShape
import Q5Bounds.Q5.Lower.Frontend.CodeRowLogicReport

/-! # Registers for the finite substitution report

Slots 12, 22, 13 and 21 hold the term, kind and operand codes.
Slots 23 through 26 are needed by equality substitution.
-/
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

def queryStage := (((((((Logic.stage.push 12).push 22).push 13).push 21).push 23).push 24).push 25).push 26

def querySlots (f : Fin 17 → Fin n) (L Z l D M c t o x y a b z w : Fin n) : Fin 20 → Fin n :=
  Fin.cases w (Fin.cases z (Fin.cases b (Fin.cases a (Fin.cases y (Fin.cases x
    (Fin.cases o (Fin.cases t (Logic.slots f L Z l D M c))))))))

structure Room (Γ : List (HF.Formula n)) (L t o x y a b z w : Fin n) : Prop where
  term : Small Γ L t (2^230)
  kind : Small Γ L o (2^230)
  source : Small Γ L x (2^230)
  target : Small Γ L y (2^230)
  first : Small Γ L a (2^230)
  second : Small Γ L b (2^230)
  left : Small Γ L z (2^230)
  right : Small Γ L w (2^230)

def probes (p : P) := P.ex 12 (.ex 22 (.ex 13 (.ex 21 (.ex 23 (.ex 24 (.ex 25 (.ex 26 p)))))))

theorem roomAt {p : P} (lim : Logic.stage.Limit (Logic.slots f L Z l D M c) L)
    (r : Room Γ L t o x y a b z w)
    (h : Fits Γ (queryStage.view (querySlots f L Z l D M c t o x y a b z w) p) d) :
    Fits Γ (Logic.stage.view (Logic.slots f L Z l D M c) (probes p)) (max d (2^230)+480) := by
  have st := lim.push t 12
  have so := st.push o 22
  have sx := so.push x 13
  have sy := sx.push y 21
  have sa := sy.push a 23
  have sb := sa.push b 24
  have sz := sb.push z 25
  have p₈ := Stage.pick (j:=26) (p:=p) sz r.right h
  have p₇ := Stage.pick (j:=25) (p:=.ex 26 p) sb r.left p₈
  have p₆ := Stage.pick (j:=24) (p:=.ex 25 (.ex 26 p)) sa r.second p₇
  have p₅ := Stage.pick (j:=23) (p:=.ex 24 (.ex 25 (.ex 26 p))) sy r.first p₆
  have p₄ := Stage.pick (j:=21) (p:=.ex 23 (.ex 24 (.ex 25 (.ex 26 p)))) sx r.target p₅
  have p₃ := Stage.pick (j:=13) (p:=.ex 21 (.ex 23 (.ex 24 (.ex 25 (.ex 26 p))))) so r.source p₄
  have p₂ := Stage.pick (j:=22) (p:=.ex 13 (.ex 21 (.ex 23 (.ex 24 (.ex 25 (.ex 26 p)))))) st r.kind p₃
  have p₁ := Stage.pick (j:=12) (p:=.ex 22 (.ex 13 (.ex 21 (.ex 23 (.ex 24 (.ex 25 (.ex 26 p)))))))
    lim r.term p₂
  exact p₁.pad (by omega)

theorem kindAt {k : Nat} (A : Base Γ) (hk : k ≤ 1)
    (no : AddSeed.Pf Γ (number o) 512) (lit : AddSeed.Pf Γ (numeralF o k) 24) :
    Fits Γ (queryStage.view (querySlots f L Z l D M c t o x y a b z w)
      (.eq (.var 22) (.lit k))) (2^230) := by
  exact Tree.checkVar (t:=queryStage) (j:=22) (k:=0) A
    ⟨.there (.there (.there (.there (.there (.there .here))))),rfl,rfl⟩
    no (.lit no (by omega) lit) (by decide)

end Q5Bounds.Frontend.SetProof.Row.Rejection.Probe.Logic.Special
end
