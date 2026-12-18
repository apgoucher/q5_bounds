import Q5Bounds.Q5.Lower.Frontend.CodeRowBinderFields
import Q5Bounds.Q5.Lower.Frontend.CodeRowReportAssembleCompare

/-! # The two labels in the universal rule

The outer proof label is 29. The test for a malformed formula
also asks whether its head differs from 9. For this negative test,
read the literal in the bounded expression and move it along the
equality to the head register.
-/
noncomputable section
namespace Q5Bounds.Frontend.SetProof.Row.Rejection.Probe.Binder
open Q5Bounds.Q5.Lower
open LaverWA0 VonNeumannArithmetic
open YesMetaZFC.Logic FirstOrder
open CodeInduction
open Source.Forcing.Arithmetic.Test (numeralF)
open SetArithmetic (rename)
open Item1SchemaChallenge (sig)
open MP.Witness.Reach (Base)
open Strong (Pf get pad ap)
open Trail (Fits)
open Calc (Tree)
open GraphKit (depth)
open private Line.rename_num from Q5Bounds.Q5.Lower.Frontend.CodeLineTheory

variable {n m : Nat} {Γ : List (HF.Formula n)} {B : SortContext sig}
  {s : Trail.Stage B m} {f : Fin m → Fin n}
  {L Z X l D M i h k v c t u d j b p w z : Fin n}

private theorem nine (A : Base Γ) (eq : Pf Γ (.eq z t) 0)
    (lit : Pf Γ (numeralF z 9) (2^225)) : Pf Γ (numeralF t 9) (2^226) := by
  have a : Order.AtRank.Agree Strong.K Γ (fun _ : Fin 1 => z) (fun _ => t) 5 :=
    fun _ => ⟨pad eq (by decide), Order.AtRank.symm (by decide) A.eq eq⟩
  have b := literalSizeAll (0 : Fin 1) 9
  have u := Order.AtRank.congr A.eq (numeralF 0 9) (by unfold Strong.K; omega)
    _ _ a (by decide)
  rw [Line.rename_num,Line.rename_num] at u
  exact pad (ap u lit) (by omega)

private theorem negative (A : Base Γ) (reg : Flag.Register s f 10 t)
    (no : Pf Γ ((numeralF t 9).imp .bot) 0) :
    Fits Γ ((s.view f (.eq (.var 10) (.lit 9))).imp .bot) (2^237) := by
  let T := s.view f (.eq (.var 10) (.lit 9))
  intro size
  change depth (T.imp .bot) ≤ _ at size
  rw [depth] at size
  have sm : depth T ≤ 2^245 := by omega
  have e := Force.addContext Γ T
  obtain ⟨i,hi,ht⟩ := reg
  have bad : Pf (T :: Γ) .bot (2^226+1+2^230) := by
    refine Calc.readTest (s:=s) (f:=f) (a:=.lit 9) (A.map e) 10 i hi ht
      (get List.mem_cons_self) sm le_rfl ?_
    intro m Δ g inc x y eq right _
    have ext := Force.comp e inc
    have A' := A.map ext
    have q := Calc.openLiteral A' 9 (by decide) right
    have neg := Strong.carry ext no
    rw [rename,Line.rename_num,rename] at neg
    exact ap neg (nine A' eq q)
  apply bad.impI.enlarge _ (by decide)
  simp only [price,depth,Strong.K]
  omega

theorem labels (A : Base Γ) (nk : AddSeed.Pf Γ (number k) 0)
    (t29 : Pf Γ (numeralF k 29) 0) (no : Pf Γ ((numeralF t 9).imp .bot) 0) :
    Fits Γ (stage.view (slots L Z X l D M i h k v c t u d j b p w)
      (Trail.Loaded.tag 29)) (2^237) ∧
    Fits Γ ((stage.view (slots L Z X l D M i h k v c t u d j b p w)
      (.eq (.var 10) (.lit 9))).imp .bot) (2^237) := by
  let f := slots L Z X l D M i h k v c t u d j b p w
  have outer : Flag.Register stage f 7 k :=
    ⟨.there (.there (.there (.there (.there (.there (.there (.there (.there .here)))))))),rfl,rfl⟩
  have inner : Flag.Register stage f 10 t :=
    ⟨.there (.there (.there (.there (.there (.there .here))))),rfl,rfl⟩
  have h29 : Tree Γ stage.slots f stage.reg (.lit 29) k 0 :=
    .lit (AddSeed.pad nk (by decide)) (by decide) t29.arithmetic
  exact ⟨(Tree.checkVar (t:=stage) (f:=f) (j:=7) A outer
    (AddSeed.pad nk (by decide)) h29 (by decide)).pad (by decide),negative A inner no⟩

end Q5Bounds.Frontend.SetProof.Row.Rejection.Probe.Binder
end
