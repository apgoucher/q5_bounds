import Q5Bounds.Q5.Lower.Frontend.CodeRowUnarySubstReplace
import Q5Bounds.Q5.Lower.Frontend.CodeRowTableSix

/-! # Locating the replacement vector and the arity in the open scan -/
noncomputable section
namespace Q5Bounds.Frontend.SetProof.Row.Rejection.Probe.One.Counter.Sub
open Q5Bounds.Q5.Lower
open LaverWA0 VonNeumannArithmetic
open YesMetaZFC.Logic FirstOrder
open Item1SchemaChallenge (sig)
open CodeInduction
open Strong (Pf pad get extra ap carry)
open GraphKit (depth depth_rename)
open SetArithmetic (rename)
open MatrixEval (P E)
open MatrixEval.Table (row)
open Trail (Fits Stage)
open Calc (Tree avoids)
open Logic.Special.Counter (Coordinate Output Issue contextAt remainingPrice chooseLabel)
open Row.Unary.Subst.Finite (field fieldMap fieldBound Compressed)
open Recognize (site)
open private Line.rename_comp from Q5Bounds.Q5.Lower.Frontend.CodeLineTheory

theorem replaceRule : Need fun Γ L σ =>
    Stage.Test Γ check σ L Stage.Clause.replace remainingPrice := by
  intro n Γ f formula c d v i₀ j₀ z' R l C M w u L Z l₀ D M₀ r bounds _ _ small _
    σ m Δ g e z a b x y k hz ha _ _ hy _
  let ρ := Stage.args6 (g ∘ σ) z a b x y k
  have image := u.map e
  have out := u.output (Z:=Z) (l₀:=l₀) (D:=D) (M₀:=M₀) (r:=r) bounds small
  obtain ⟨_,_,range⟩ := image.range
  have book : Book Δ check.six ρ (g ∘ f) (g d) (g v) (g L) (g R) :=
    ⟨image.scope,image.paid,.reg ⟨.there (.there (.there (.there (.there (.there (.there (.there (.there (.here))))))))),rfl,rfl⟩ range.span.nr,
      g l,g M,g C,g w,(out.1.map e).six z a b x y k,image.data⟩
  exact book.replace (z:=z) (i:=a) (y:=y)
    (.reg ⟨.there (.there (.there (.there (.there (.here))))),rfl,rfl⟩ hz.num.arithmetic)
    (.reg ⟨.there (.there (.there (.there (.there (.there (.there (.there (.there (.there (.there (.there (.there (.there (.there (.here))))))))))))))),rfl,rfl⟩ range.nd)
    ⟨.there (.there (.there (.there (.there (.there (.there (.there (.there (.there (.there (.there (.there (.there (.here)))))))))))))),rfl,rfl⟩
    ⟨.there (.there (.there (.there (.here)))),rfl,rfl⟩ ⟨.there (.here),rfl,rfl⟩ range.nv ha.num.arithmetic hy.num.arithmetic

end Q5Bounds.Frontend.SetProof.Row.Rejection.Probe.One.Counter.Sub
end
