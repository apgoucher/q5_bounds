import Q5Bounds.Q5.Lower.Frontend.CodeRowTableInstHits

/-! # The two special term clauses under all six numerical binders

Register 12 retains the replacement term. If its value is zero the
replacement condition is false already, including in a vacuity table.
-/
noncomputable section
namespace Q5Bounds.Frontend.SetProof.Row.Rejection.Probe.Logic.Special.Counter
open Q5Bounds.Q5.Lower
open LaverWA0 VonNeumannArithmetic
open YesMetaZFC.Logic FirstOrder
open Item1SchemaChallenge (sig)
open CodeInduction
open MatrixEval (P E)
open MatrixEval.Coding (pair)
open MP.Witness.Reach (Base)
open Trail (Stage Fits)
open Calc (Tree avoids)
open Strong (Pf pad)
open Alignment (Directory)
open Source.Forcing.Arithmetic.Test (pairF numeralF tagged)
open SetArithmetic (rename)
open GraphKit (depth depth_rename)
open private Line.rename_comp Line.rename_num from Q5Bounds.Q5.Lower.Frontend.CodeLineTheory
open DecoderArithmetic.Values (num carry)
variable {B : SortContext sig} {n m j k d e : Nat} {Γ : List (HF.Formula n)}
  {t : Stage B m} {f : Fin m → Fin n} {L R a b x y z : Fin n}
  {α β γ : E} {p q : P}
  {u : Nat} {Δ : List (HF.Formula u)} {g : Fin n → Fin u}
variable {U T D N l M c v h i r w : Fin n} {erase insert : Bool}

open Row.Rejection.Flag (Register)
open HistoryAgreement.Graph (Ground)
open Recognize (site)

theorem fixedTest (C : MP.Context Γ U) (G : Ground Γ U)
    (table : Directory Γ erase insert U T D x r w l M v)
    (out : Output Γ t f L R l M c v) (radius : Tree Γ t.slots f t.reg (.var 14) R 3) :
    Stage.Test Γ t f L Stage.Clause.fixed remainingPrice := by
  intro m Δ g e z a b y t' k hz ha _ _ _ _
  have surf := atSix (out.map e) (radius.map e) (C.map e) (G.map e)
    (.inst (table.map e)) z a b y t' k hz
  refine fixedUsing (C.map e) (table.map e) ((out.map e).six z a b y t' k)
    surf.pos surf.radius (i:=a) ?_ ha.num
  exact .reg ⟨.there (.there (.there (.there .here))),rfl,rfl⟩ ha.num.arithmetic

private theorem variableAt (arg : Register t f 12 x) (z a b y v k : Fin n) :
    Register t.six (Stage.args6 f z a b y v k) 12 x := by
  have a₀ := arg.push z (u:=15) (by decide)
  have a₁ := a₀.push a (u:=16) (by decide)
  have a₂ := a₁.push b (u:=17) (by decide)
  have a₃ := a₂.push y (u:=18) (by decide)
  have a₄ := a₃.push v (u:=19) (by decide)
  exact a₄.push k (u:=20) (by decide)

theorem insertTest (C : MP.Context Γ U) (G : Ground Γ U)
    (table : Directory Γ erase true U T D x r w l M v)
    (out : Output Γ t f L R l M c v) (radius : Tree Γ t.slots f t.reg (.var 14) R 3)
    (nx : Pf Γ (number x) 512) (arg : Register t f 12 x) :
    Stage.Test Γ t f L Stage.Clause.insert remainingPrice := by
  intro m Δ g e z a b y t' k hz _ _ _ _ _ size
  have surf := atSix (out.map e) (radius.map e) (C.map e) (G.map e)
    (.inst (table.map e)) z a b y t' k hz
  let P := number (g x)
  have ext := Force.addContext Δ P
  have j := Force.comp e ext
  have reg := variableAt (arg.map g) z a b y t' k
  have tree : Tree (P::Δ) t.six.slots (Stage.args6 (g ∘ f) z a b y t' k) t.six.reg
      (.var 12) (g x) 3 := .reg reg (AddSeed.get List.mem_cons_self)
  have tc := insertUsing (C.map j) (table.map j) (((out.map e).six z a b y t' k).map ext)
    (surf.pos.map ext) (surf.radius.map ext) tree
  exact pad ((tc size).inlineProof (MP.numMap e nx)) (by unfold remainingPrice; decide)

private theorem zeroClash (A : Base Γ) (reg : Register t f 12 x)
    (nx : AddSeed.Pf Γ (number x) 512) (zero : AddSeed.Pf Γ (numeralF x 0) 24) :
    Fits Γ (t.view f Stage.Clause.insert) remainingPrice := by
  let X := t.view f (.eq (.var 12) (.lit 0))
  let Y := t.view f (Stage.Clause.hit 0 (Stage.Clause.bnd (.var 15)) (.var 12))
  change Fits Γ (.imp (.imp X .bot) Y) _
  intro size
  rw [depth,depth] at size
  have u : Pf Γ X (2^230) := Tree.checkVar (t:=t) (j:=12) (k:=0)
    A reg nx (.lit nx (by decide) zero) (by decide) (by change depth X ≤ _; omega)
  let N := X.imp .bot
  have bad := Strong.ap (Strong.get (Γ:=N::Γ) (p:=N) (d:=0) List.mem_cons_self) (Strong.extra N u)
  apply (Strong.extra (Y.imp .bot) bad).impI.classical.impI.enlarge _ (by unfold remainingPrice; decide)
  simp only [price,Strong.K,N,depth]
  omega

theorem skipTest (A : Base Γ) (reg : Register t f 12 x)
    (nx : AddSeed.Pf Γ (number x) 0) (zero : AddSeed.Pf Γ (numeralF x 0) 0) :
    Stage.Test Γ t f L Stage.Clause.insert remainingPrice := by
  intro m Δ g e z a b y t' k _ _ _ _ _ _
  have lit := carry e zero
  rw [Line.rename_num] at lit
  exact zeroClash (A.map e) (variableAt (reg.map g) z a b y t' k)
    (AddSeed.pad (num e nx) (by decide)) (AddSeed.pad lit (by decide))

theorem replacement {f : Fin 17 → Fin n} {Z l₀ D₀ M₀ h o p q u s : Fin n} :
    Register stage (slots (querySlots f L Z l₀ D₀ M₀ h x o a b p q u s) R l c M) 12 x :=
  ⟨.there (.there (.there (.there (.there (.there (.there (.there (.there (.there (.there .here)))))))))),rfl,rfl⟩

end Q5Bounds.Frontend.SetProof.Row.Rejection.Probe.Logic.Special.Counter
end
