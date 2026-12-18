import Q5Bounds.Q5.Lower.Frontend.CodeRowUnaryVariableSteps

/-! # Initial free variables of generalization and strengthening

The first six registers of the scan are fresh. Register 10 still holds
the arity chosen before the table was constructed. The two tags choose
opposite orders for the operands of a successor comparison.
-/
noncomputable section
namespace Q5Bounds.Frontend.SetProof.Row.Rejection.Probe.One.Counter
open Q5Bounds.Q5.Lower
open LaverWA0 VonNeumannArithmetic
open YesMetaZFC.Logic FirstOrder
open Item1SchemaChallenge (sig)
open CodeInduction
open MatrixEval (P E)
open Trail (Stage Fits)
open Calc (Tree)
open Logic.Special.Counter (contextAt atSix remainingPrice)
open Trail.Stage.Clause (free bnd hit)

private theorem byTag (flag : Bool) (p : P)
    (run : ∀ {n m : Nat} {Γ : List (HF.Formula n)}
      {B : SortContext sig} {t : Stage B m} {f : Fin m → Fin n} {z i r : Fin n},
      VarFrame Γ flag t f z i r → Fits Γ (t.view f p) (varCost+40100)) :
    Need fun Γ L σ => Stage.Test Γ check σ L
      (.imp (.eq (.var 7) (.lit (if flag then 29 else 30))) p) remainingPrice := by
  intro n Γ f head c d v i₀ j₀ N R l C M w u L Z l₀ D M₀ a₀ r bounds _ _ small _
    σ m Δ g e z a b x y k hz ha _ _ _ _
  let ρ := Stage.args6 (g ∘ σ) z a b x y k
  have reg : Flag.Register check.six ρ 7 (g (f 5)) :=
    sixTag (f:=f) (L:=L) (Z:=Z) (l₀:=l₀) (D:=D) (M₀:=M₀) (c:=c) (d:=d) (v:=v)
      (i₀:=i₀) (j₀:=j₀) (a₀:=a₀) (r:=r) (R:=R) (l:=l) (C:=C) (M:=M) g z a b x y k
  have image := u.map e
  by_cases same : head = flag
  · subst flag
    have out := u.output (Z:=Z) (l₀:=l₀) (D:=D) (M₀:=M₀) (a:=a₀) (r:=r) bounds small
    have surf := atSix (out.1.map e) (out.2.map e)
      (contextAt image.scope) (decoderGround.map image.scope) (.one image.data)
      z a b x y k hz
    obtain ⟨_,_,range⟩ := image.range
    have arity : Tree Δ check.six.slots ρ check.six.reg (.var 10) (g d) 3 :=
      .reg ⟨(.there (.there (.there (.there (.there (.there (.there (.there (.there (.there (.there (.there (.there (.there (.there .here))))))))))))))),rfl,rfl⟩ range.nd
    have frame : VarFrame Δ head check.six ρ z a (g d) :=
      ⟨surf.pos,.reg ⟨.there (.there (.there (.there .here))),rfl,rfl⟩ ha.num.arithmetic,
       arity,ha.num,g ∘ f,g L,g R,g l,g M,g C,g w,g c,g N,
       image.scope,image.paid,(out.1.map e).six z a b x y k,surf.radius,image.data,
       image.parent,image.next.enlarge (by decide) le_rfl,image.arity⟩
    exact (skipPremise (.eq (.var 7) (.lit (if head then 29 else 30))) (run frame)).pad
      (by unfold remainingPrice varCost; decide)
  exact wrongGuard (lookupBase.map image.scope) reg (i:=if head then 29 else 30)
    (j:=if flag then 29 else 30) (by split <;> decide) (by split <;> decide)
    (by cases head <;> cases flag <;> first | contradiction | decide)
    image.label p

theorem headRule : Need fun Γ L σ =>
    Stage.Test Γ check σ L Stage.Clause.head remainingPrice :=
  byTag true (.imp (.lt (.lit 0) (.var 10))
    (hit 0 (free (.lit 0)) (bnd (.var 15)))) (fun w => w.head)

theorem skipRule : Need fun Γ L σ =>
    Stage.Test Γ check σ L Stage.Clause.skip remainingPrice :=
  byTag true (.imp (.lt nextIndex (.var 10))
    (hit 0 (free nextIndex) (free (.var 16)))) (fun w => w.skip)

theorem shiftRule : Need fun Γ L σ =>
    Stage.Test Γ check σ L Stage.Clause.shift remainingPrice :=
  byTag false (.imp (.lt (.var 16) (.var 10))
    (hit 0 (free (.var 16)) (free nextIndex))) (fun w => w.shift)

end Q5Bounds.Frontend.SetProof.Row.Rejection.Probe.One.Counter
end
