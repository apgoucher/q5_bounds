import Q5Bounds.Q5.Lower.Frontend.CodeRowTableBase
import Q5Bounds.Q5.Lower.Frontend.CodeRowUnaryOutput

/-! # The substitution branch under a binder or strengthening

The original label is still in register 7 after all six quantifiers.
A comparison with a different literal would identify two numbers, one
of which is a strict member of the other.
-/
noncomputable section
namespace Q5Bounds.Frontend.SetProof.Row.Rejection.Probe.One.Counter
open Q5Bounds.Q5.Lower
open LaverWA0 VonNeumannArithmetic
open YesMetaZFC.Logic FirstOrder
open Item1SchemaChallenge (sig)
open CodeInduction
open MatrixEval (P)
open Trail (Stage Fits)
open Logic.Special.Counter (literalLess remainingPrice)
open Source.Forcing.Arithmetic.Test (numeralF)
open GraphKit (depth)
open MP.Witness.Reach (Base)
open Strong (Pf pad extra get)
open private Line.rename_num from Q5Bounds.Q5.Lower.Frontend.CodeLineTheory

variable {n m i j : Nat} {Γ : List (HF.Formula n)}
  {B : SortContext sig} {t : Stage B m} {f : Fin m → Fin n}
  {k y : Fin n}

private theorem distinct (A : Base Γ) (hi : i ≤ 31) (hj : j ≤ 31) (ne : i ≠ j)
    (a : AddSeed.Pf Γ (numeralF k i) 24) (b : AddSeed.Pf Γ (numeralF y j) 24)
    (h : AddSeed.Pf Γ (.eq y k) 0) : AddSeed.Pf Γ .bot 65000 := by
  have E := A.facts.data.basis.env
  have hit : AddSeed.Pf Γ (.mem k k) 64000 := by
    rcases lt_or_gt_of_ne ne with lt | gt
    · exact AddSeed.pad (AddSeed.ap (E.mem (E.refl k) h) (literalLess A lt hj a b)) (by omega)
    exact AddSeed.pad (AddSeed.ap (E.mem h (E.refl k)) (literalLess A gt hi b a)) (by omega)
  have no : Deriv Γ (.all (.all (.imp (.mem 1 0) (.imp (.mem 0 1) .bot)))) 0 0 :=
    .hyp A.facts.data.basis.reg
  exact ((((no.allE k).allE k).mp hit).mp hit).enlarge (of_decide_eq_true rfl) (by decide)

private theorem rejectLiteral (A : Base Γ) (reg : Flag.Register t f 7 k)
    (hi : i ≤ 31) (hj : j ≤ 31) (ne : i ≠ j)
    (tag : AddSeed.Pf Γ (numeralF k i) 0)
    (src : Pf Γ (t.view f (.eq (.var 7) (.lit j))) 0)
    (sm : depth (t.view f (.eq (.var 7) (.lit j))) ≤ 2^245) :
    Pf Γ .bot (2^231) := by
  obtain ⟨u,hu,hk⟩ := reg
  refine pad (Calc.readTest (s:=t) (f:=f) (a:=.lit j) (d:=2^226) A 7 u hu hk src sm le_rfl ?_)
    (by decide)
  intro m Δ g e x y eq right _
  have num := Calc.openLiteral (A.map e) j hj right
  have tag' := DecoderArithmetic.Values.carry e tag
  rw [Line.rename_num] at tag'
  let V := numeralF y j
  have bad := distinct ((A.map e).map (Force.addContext Δ V)) hi hj ne
    (AddSeed.pad (AddSeed.extra V tag') (by decide)) (y:=y) (AddSeed.get List.mem_cons_self)
    (AddSeed.extra V eq.arithmetic)
  exact pad ((bad.enlarge (show AddSeed.K ≤ Strong.K by decide) le_rfl).inlineProof num) (by decide)

theorem wrongGuard (A : Base Γ) (reg : Flag.Register t f 7 k)
    (hi : i ≤ 31) (hj : j ≤ 31) (ne : i ≠ j)
    (tag : AddSeed.Pf Γ (numeralF k i) 0) (p : P) :
    Fits Γ (t.view f (.imp (.eq (.var 7) (.lit j)) p)) remainingPrice := by
  let q := t.view f (.eq (.var 7) (.lit j))
  let r := t.view f p
  change Fits Γ (q.imp r) _
  intro size
  rw [depth] at size
  have e := Force.addContext Γ q
  have bad := rejectLiteral (A.map e) reg hi hj ne (AddSeed.extra q tag)
    (get List.mem_cons_self) (by change depth q ≤ _; omega)
  apply (extra (r.imp .bot) bad).impI.classical.impI.enlarge _ (by decide)
  simp only [price,Strong.K,depth]
  omega

theorem sixTag {f : Fin 17 → Fin n} {L Z l₀ D M₀ c d v i₀ j₀ a₀ r R l C M : Fin n}
    {s : Nat} (g : Fin n → Fin s) (h a b x y w : Fin s) :
    let σ := table (One.slots L Z (f 12) l₀ D M₀ (f 11) (f 6) (f 5) (f 4) c d v i₀ j₀ a₀ r) R l C M
    Flag.Register check.six (Stage.args6 (g ∘ σ) h a b x y w) 7 (g (f 5)) :=
  ⟨(.there (.there (.there (.there (.there (.there (.there (.there (.there (.there (.there (.there (.there (.there (.there (.there (.there (.there .here)))))))))))))))))),rfl,rfl⟩

theorem noReplace : Need fun Γ L σ =>
    Stage.Test Γ check σ L Stage.Clause.replace remainingPrice := by
  intro n Γ f head c d v i₀ j₀ N R l C M w u L Z l₀ D M₀ a₀ r _ _ _ _ _
    σ m Δ g e h a b x y k _ _ _ _ _ _
  have reg : Flag.Register check.six (Stage.args6 (g ∘ σ) h a b x y k) 7 (g (f 5)) :=
    sixTag (f:=f) (L:=L) (Z:=Z) (l₀:=l₀) (D:=D) (M₀:=M₀) (c:=c) (d:=d) (v:=v)
      (i₀:=i₀) (j₀:=j₀) (a₀:=a₀) (r:=r) (R:=R) (l:=l) (C:=C) (M:=M) g h a b x y k
  unfold Stage.Clause.replace Stage.Clause.atTag
  exact wrongGuard (lookupBase.map (u.map e).scope) reg
    (i:=if head then 29 else 30) (j:=31) (by split <;> decide) (by decide)
    (by split <;> decide) (u.map e).label _

end Q5Bounds.Frontend.SetProof.Row.Rejection.Probe.One.Counter
end
