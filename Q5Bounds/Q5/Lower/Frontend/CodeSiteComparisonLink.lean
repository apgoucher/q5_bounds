import Q5Bounds.Q5.Lower.Frontend.CodeSiteComparisonReplay
import Q5Bounds.Q5.Lower.Frontend.CodeSiteComparisonValue
import Q5Bounds.Q5.Lower.Frontend.CodeSiteComparisonDeny
import Q5Bounds.Q5.Lower.Frontend.CodeSitePositiveInput

/-! # Sending the parsed sentence back to the comparison test

Register 10 receives the actual hole of the parsed shell. The arithmetical
comparison must now see the very same input as the decoder. Consequently a
mismatch on this pair of codes, at any sufficiently large finite limit,
contradicts the denial of the rejection search.
-/
noncomputable section
namespace Q5Bounds.Frontend.SetProof.Prepared.Comparison
open Q5Bounds.Q5.Lower
open LaverWA0 VonNeumannArithmetic
open CodeInduction
open SetArithmetic (rename three)
open GraphKit (depth depth_rename)
open MatrixEval (P E)
open MatrixEval.Coding (pair)
open MatrixEval.Table (testTerms testFormulas one row)
open Source.Forcing.Arithmetic.Test (pairF numeralF)
open Row.MP.Witness.Reach (Base)
open Row.Rejection.Trail (Stage Fits Small initial start done)
open Row.Rejection.Probe.Calc (Tree)
open Strong (Pf pad carry ap get)
open private Line.rename_comp from Q5Bounds.Q5.Lower.Frontend.CodeLineTheory
variable {n m d : Nat} {Γ : List (HF.Formula n)} {Δ : List (HF.Formula m)}
  {g : Fin n → Fin m} {X x r y w L l c M Z a i h b T D U v s j B : Fin n}

namespace Root
open MatrixEval.RejectPath (Pattern)
open MatrixEval.RejectRoot.Numeric (mismatch)
open Row.Rejection.Probe

variable {σ : Fin 6 → Fin n} {G : HF.Formula 1} {ν z p u : Fin n}

def linkStage := inner.push 11
def linkSlots (X x b u w L : Fin n) : Fin 6 → Fin n :=
  Fin.cases u (Comparison.split X x b w L)
def question := mismatch ArithmeticPath.canonical
def sameInput := P.eq (.var 1) equationExpr

private theorem simpleBody (t : Pattern) : simple (variableBody t) := by
  induction t with
  | node _ _ l r => exact ⟨l,r⟩
  | _ => trivial

theorem same (B : Input Γ G σ x z p u a ν)
    (zero : AddSeed.Pf Γ (numeralF z 0) 0)
    (tree : Logic.Read Γ b b b b (shell .x) a) (w L : Fin n) :
    Fits Γ (linkStage.view (linkSlots (σ 1) x b u w L) sameInput) (2^230+48) := by
  let N := number (σ 1)
  let R := number (σ 5)
  let Δ := R :: N :: Γ
  have e := Force.comp (Force.addContext Γ N) (Force.addContext (N :: Γ) R)
  have C := B.map e
  let f := linkSlots (σ 1) x b u w L
  have na : AddSeed.Pf Δ N 512 := AddSeed.get (.tail _ List.mem_cons_self)
  have nr : AddSeed.Pf Δ R 512 := AddSeed.get List.mem_cons_self
  have right := formTree (t:=linkStage) (f:=f) ⟨.there .here,rfl,rfl⟩ C.na (tree.map e)
  have left : Tree Δ linkStage.slots f linkStage.reg (.var 1) (σ 1) 0 :=
    .reg ⟨.there (.there (.there (.there (.there .here)))),rfl,rfl⟩ na
  have c : Tree Δ linkStage.slots f linkStage.reg equationExpr (σ 1) 50 :=
    .node na (initialFact C.request)
      (.reg ⟨.there (.there .here),rfl,rfl⟩ (initialFact C.nx))
      (.node nr (initialFact C.upper)
        (.node (initialFact C.np) (initialFact C.lower)
          (.lit (initialFact C.nz) (by decide) (AddSeed.extra R (AddSeed.extra N
            (AddSeed.pad zero (by decide))))) right)
        (.reg ⟨.here,rfl,rfl⟩ (initialFact C.nu)))
  have simpleExpr : simple equationExpr := ⟨trivial,⟨trivial,simpleBody (shell .x)⟩,trivial⟩
  have stamp := check (s:=linkStage.slots) (f:=f) (ρ:=linkStage.reg) C.book.basis left c simpleExpr (by rw [exactWeight];decide) (by decide)
  intro small
  exact pad (((stamp small).inlineProof (Strong.extra N B.book.root)).inlineProof B.book.num) (by decide)

theorem noLink (B : Input Γ G σ x z p u a ν)
    (zero : AddSeed.Pf Γ (numeralF z 0) 0)
    (tree : Logic.Read Γ b b b b (shell .x) a)
    (nw : Pf Γ (number w) 512) (nL : Pf Γ (number L) 512)
    (sx : Small Γ L x (2^230)) (sb : Small Γ L b (2^230)) (su : Small Γ L u (2^230))
    (bad : Fits Γ (linkStage.view (linkSlots (σ 1) x b u w L) question) d) :
    Pf Γ .bot (max d (2^230)+327) := by
  let tail := P.both sameInput question
  have e := same B zero tree w L
  have r := Stage.both (u:=linkStage) (f:=linkSlots (σ 1) x b u w L)
    (p:=sameInput) (q:=question) e bad
  have lim := start L w (σ 1)
  have t := Stage.pick (j:=11) (p:=tail) ((lim.push x 9).push b 10) su r
  have q := Stage.pick (j:=10) (p:=.ex 11 tail) (lim.push x 9) sb t
  have v := Stage.pick (j:=9) (p:=.ex 10 (.ex 11 tail)) lim sx q
  exact pad (noMismatch B.book.no nw nL v) (by omega)

end Root

end Q5Bounds.Frontend.SetProof.Prepared.Comparison
end
