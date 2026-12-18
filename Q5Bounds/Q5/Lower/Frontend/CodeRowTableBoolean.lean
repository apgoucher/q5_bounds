import Q5Bounds.Q5.Lower.Frontend.CodeRowTableConstantCode
import Q5Bounds.Q5.Lower.Frontend.CodeRowTableConstants
import Q5Bounds.Q5.Lower.Frontend.CodeRowTableHit

/-! # Writing the two atomic formula constants at an arbitrary stack depth

Both logical substitution and unary comparison test the same pair of
codes. The proof chooses the two numerical labels and uses the semantic
entry of the actual table, including the deletion guard for vacuity.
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
variable {B : SortContext sig} {n m j k d e : Nat} {Γ : List (HF.Formula n)}
  {t : Stage B m} {f : Fin m → Fin n} {L R a b x y z : Fin n}
  {α β γ : E} {p q : P}
  {u : Nat} {Δ : List (HF.Formula u)} {g : Fin n → Fin u}
variable {U T D N l M c v h i : Fin n}

theorem Surface.constant (flag : Bool) (src : Surface Γ t f L R z) :
    Fits Γ (t.view f (Trail.Stage.Clause.hit 1 (constantExpr flag) (constantExpr flag)))
      remainingPrice := by
  intro size
  obtain ⟨_,_,_,_,_,_,_,out,_,_⟩ := src.data
  refine pad (atConstant (d:=max (2^232+12000) (2^231)+2^224+2^220)
    out.A flag size ?_) (by unfold remainingPrice; decide)
  intro m Δ g e tag h i a nt lab code
  have active := src.map e
  obtain ⟨l,M,c,v,U,T,D,o,C,G,data⟩ := active.data
  have issue : Issue Δ 1 (g z) a a tag l M v (2^232+12000) := data.constant C o.A G flag code.result code.head code.zero
    code.tag code.build code.nil (g z) tag
  have safe : avoids 11 (constantExpr flag) := ⟨trivial,trivial⟩
  have tree := code.tree (t:=t) (f:=g ∘ f)
  have w := o.hit (j:=1) (by decide) (AddSeed.pad nt (by decide)) (AddSeed.pad lab (by decide))
    active.pos tree tree safe safe active.radius issue
  rw [Stage.view, Line.rename_comp]
  exact w (by rw [Stage.view,depth_rename] at size ⊢; exact size)

end Q5Bounds.Frontend.SetProof.Row.Rejection.Probe.Logic.Special.Counter
end
