import Q5Bounds.Q5.Lower.Frontend.CodeRowUnarySubstCompressed
import Q5Bounds.Q5.Lower.Frontend.CodeRowUnaryExtraCells
import Q5Bounds.Q5.Lower.Frontend.CodeRowTrailCloseClause
import Q5Bounds.Q5.Lower.Frontend.CodeRowLogicMissingClose

/-! # The common interface of the three comparison tables -/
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

/-- A single choice fixes the semantic test for a row. -/
inductive Contents (Γ : List (HF.Formula n)) (U T D l M v : Fin n) : Prop
  | one {head N} : Compressed Γ head U T D N l M v → Contents Γ U T D l M v
  | inst {erase insert x p q} : Directory Γ erase insert U T D x p q l M v →
      Contents Γ U T D l M v
  | subst {N V} : Row.Unary.Subst.Finite.Compressed Γ U T D N V l M v →
      Contents Γ U T D l M v

structure Surface (Γ : List (HF.Formula n)) (t : Stage B m) (f : Fin m → Fin n)
    (L R z : Fin n) : Prop where
  pos : Tree Γ t.slots f t.reg (.var 15) z 3
  radius : Tree Γ t.slots f t.reg (.var 14) R 3
  data : ∃ l M c v U T D, Output Γ t f L R l M c v ∧ MP.Context Γ U ∧
    Ground Γ U ∧ Contents Γ U T D l M v

theorem Contents.map (src : Contents Γ U T D l M v) (i : Force.extend g Γ Δ) :
    Contents Δ (g U) (g T) (g D) (g l) (g M) (g v) := by
  cases src with
  | one data => exact .one (data.map i)
  | inst data => exact .inst (data.map i)
  | subst data => exact .subst (data.map i)

theorem Surface.map (src : Surface Γ t f L R z) (i : Force.extend g Γ Δ) :
    Surface Δ t (g ∘ f) (g L) (g R) (g z) := by
  obtain ⟨l,M,c,v,U,T,D,out,C,G,data⟩ := src.data
  exact ⟨src.pos.map i,src.radius.map i,g l,g M,g c,g v,g U,g T,g D,
    out.map i,C.map i,G.map i,data.map i⟩

def remainingPrice := 2^232 + 2^224 + 2^222

end Q5Bounds.Frontend.SetProof.Row.Rejection.Probe.Logic.Special.Counter
end
