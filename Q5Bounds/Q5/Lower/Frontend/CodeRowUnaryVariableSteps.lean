import Q5Bounds.Q5.Lower.Frontend.CodeRowUnaryVariableFrame

/-! # Interpreting the arity guard and the two directions of the shift -/
noncomputable section
namespace Q5Bounds.Frontend.SetProof.Row.Rejection.Probe.One.Counter
open Q5Bounds.Q5.Lower
open LaverWA0 VonNeumannArithmetic
open YesMetaZFC.Logic FirstOrder
open Item1SchemaChallenge (sig)
open CodeInduction
open MatrixEval (P E)
open Trail (Stage Fits)
open Calc (Tree avoids)
open Logic.Special.Counter (Output Issue contextAt remainingPrice chooseLabel)
open Source.Forcing.Arithmetic.Test (numeralF tagged)
open GraphKit (depth depth_rename)
open SetArithmetic (rename)
open MP.Witness.Reach (Base)
open Strong (Pf pad extra get)
open Recognize (site)
open private Line.rename_num Line.rename_comp from Q5Bounds.Q5.Lower.Frontend.CodeLineTheory

variable {n m d e j : Nat} {Γ : List (HF.Formula n)}
  {B : SortContext sig} {t : Stage B m} {f : Fin m → Fin n}
  {Q : HF.Formula n} {z i k a b h N L R c v l M : Fin n} {α β : E}
  {u : Nat} {Δ : List (HF.Formula u)} {g : Fin n → Fin u}

open Row.Unary.Alignment (headRow generalFree weakenFree)
open Strong (ap carry)
open Trail.Stage.Clause (free bnd hit)
variable {flag : Bool} {r : Fin n} {q : P}

theorem VarFrame.guard (F : VarFrame Γ flag t f z i r)
    (p : Tree Γ t.slots f t.reg α k 2)
    (run : ∀ {Δ : List (HF.Formula n)}, Force.extend id Γ Δ → Pf Δ (.mem k r) 0 →
      Fits Δ (t.view f q) varCost) :
    Fits Γ (t.view f (.imp (.lt α (.var 10)) q)) (varCost+100) := by
  let test := t.view f (.lt α (.var 10))
  let e := Force.addContext Γ test
  let a := HF.Formula.mem k r
  have body := run (Force.addContext Γ a) (get List.mem_cons_self)
  intro sm
  change depth (.imp test (t.view f q)) ≤ _ at sm
  have h := sm
  rw [depth] at h
  have low : Pf (test::Γ) a (2^231) :=
    Tree.readLess (t:=t) (f:=f) (F.base.map e)
      ((p.map e).raise (by decide)) (F.limit.map e)
      (get List.mem_cons_self) (by change depth test ≤ _; omega)
  have act := body.imp (by rw [depth]; unfold a; rw [depth]; omega)
  exact (ap (extra test act) low).impI.enlarge (max_le le_rfl
    (by unfold price Strong.K; omega)) (by unfold varCost; decide)

theorem VarFrame.withNext (F : VarFrame Γ flag t f z i r)
    (run : ∀ {u : Nat} {Δ : List (HF.Formula u)} {g : Fin n → Fin u},
      Force.extend g Γ Δ → ∀ k, Pf Δ (successor (g i) k) 0 →
      Tree Δ t.slots (g ∘ f) t.reg nextIndex k 2 →
      Fits Δ (t.view (g ∘ f) q) (varCost+100)) :
    Fits Γ (t.view f q) (varCost+40100) := by
  intro size
  refine atNextIndex (t:=t) (d:=varCost+100) F.base F.arg size ?_
  intro u Δ g e k succ a
  rw [Stage.view,Line.rename_comp]
  exact run e k succ a (by rw [Stage.view,depth_rename] at size ⊢;exact size)

private theorem cleanNext : avoids 11 nextIndex := ⟨show (16:Nat) ≠ 11 by decide,trivial⟩
private theorem cleanArg : avoids 11 (.var 16) := by rw [avoids];decide

theorem VarFrame.head (F : VarFrame Γ true t f z i r) :
    Fits Γ (t.view f (.imp (.lt (.lit 0) (.var 10))
      (hit 0 (free (.lit 0)) (bnd (.var 15))))) (varCost+40100) := by
  intro size
  refine pad (chooseLabel (j:=0) (d:=varCost+2) F.base (by decide) size ?_) (by decide)
  intro u Δ g e o no zero
  have image := F.map e
  have depthArg : Tree Δ t.slots (g ∘ f) t.reg (.var 15) (g z) 2 := by
    cases image.pos with | reg v n => exact .reg v n
  have tree : Tree Δ t.slots (g ∘ f) t.reg (.lit 0) o 2 :=
    .lit (AddSeed.pad no (by decide)) (by decide) (AddSeed.pad zero (by decide))
  have sem : Fits Δ (t.view (g ∘ f) (hit 0 (free (.lit 0)) (bnd (.var 15)))) varCost := by
    refine image.compare (j:=0) tree depthArg (by decide) trivial (by rw [avoids];decide) ?_
    intro w Θ h j a b ta tb U T D N c _ _ _ _
    rw [numeralF] at zero
    have empty : Pf Θ (VonNeumannArithmetic.empty (h o)) 0 :=
      (DecoderArithmetic.Values.carry j zero).enlarge (by decide) le_rfl
    exact pad (headRow empty ta tb) (by decide)
  have yes := skipPremise (.lt (.lit 0) (.var 10)) sem
  rw [Stage.view,Line.rename_comp]
  exact yes (by rw [Stage.view,depth_rename] at size ⊢;exact size)

theorem VarFrame.skip (F : VarFrame Γ true t f z i r) :
    Fits Γ (t.view f (.imp (.lt nextIndex (.var 10))
      (hit 0 (free nextIndex) (free (.var 16))))) (varCost+40100) := by
  refine F.withNext ?_
  intro u Δ g e k succ next
  have image := F.map e
  refine image.guard next ?_
  intro Θ j less
  refine (image.map j).compare (j:=1) (next.map j) ((image.arg.map j).raise (by decide))
    (by decide) cleanNext cleanArg ?_
  intro w Ξ h l a b ta tb U T D N c _ _ _ arity
  have eq : h (g r) = N := arity
  subst N
  have v := Force.comp j l
  exact pad (generalFree (MP.numMap v image.num) (carry v succ) (carry l less) ta tb)
    (by decide)

theorem VarFrame.shift (F : VarFrame Γ false t f z i r) :
    Fits Γ (t.view f (.imp (.lt (.var 16) (.var 10))
      (hit 0 (free (.var 16)) (free nextIndex)))) (varCost+40100) := by
  refine F.withNext ?_
  intro u Δ g e k succ next
  have image := F.map e
  refine image.guard (image.arg.raise (by decide)) ?_
  intro Θ j less
  refine (image.map j).compare (j:=1) ((image.arg.map j).raise (by decide)) (next.map j)
    (by decide) cleanArg cleanNext ?_
  intro w Ξ h l a b ta tb U T D N c A nc step arity
  have eq : h (g r) = c := arity
  subst c
  have v := Force.comp j l
  exact weakenFree A nc step (MP.numMap v image.num) (carry v succ) (carry l less) ta tb

end Q5Bounds.Frontend.SetProof.Row.Rejection.Probe.One.Counter
end
