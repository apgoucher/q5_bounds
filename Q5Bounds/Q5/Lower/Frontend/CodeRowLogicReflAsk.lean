import Q5Bounds.Q5.Lower.Frontend.CodeRowLogicReflReplay
import Q5Bounds.Q5.Lower.Frontend.CodeRowLogicSpecialReport

/-! # The four query alternatives in equality substitution -/
noncomputable section
namespace Q5Bounds.Frontend.SetProof.Row.Rejection.Probe.Logic.Equal
open Q5Bounds.Q5.Lower
open Q5Bounds.Choice.SetForcing
open Q5Bounds.Choice.SetForcing.Certificate (tripleF)
open LaverWA0 VonNeumannArithmetic
open CodeInduction
open Source.Forcing
open Source.Forcing.Arithmetic.Test (numeralF pairF)
open MatrixEval.RejectPath (Pattern)
open Strong (Pf pad fit get carry extra ap)
open SetArithmetic (rename two three)
open GraphKit (depth depth_and depth_rename)
open Recognize (site)
open Children (up bindSlots)
open DecoderArithmetic (Build done)
open MP (Move sat satDepth)
open MP.Tag (mapPair mapLit openCode cancel)
open MP.Tag.Shell (injective)
open private MP.parts from Q5Bounds.Q5.Lower.Frontend.CodeRowMPInversion
open private Line.rename_number Line.rename_comp Line.rename_and Line.rename_ex Line.rename_or
  from Q5Bounds.Q5.Lower.Frontend.CodeLineTheory
variable {n m d : Nat} {Γ : List (HF.Formula n)} {Δ : List (HF.Formula m)}
  {X Y Z W a t r x y i j k u v U T D σ : Fin n}
  {f : Fin 17 → Fin n} {g : Fin n → Fin m} {p q : HF.Formula n}

open MatrixEval (E P)
open MatrixEval.RejectPath
open MP.Witness.Reach (Base)
open Trail (Fits Stage Small)
open Calc (Tree)
open Special (querySlots queryStage Room)
variable {L O l M c o b w z : Fin n}

def terms25 : P :=
  .both (.eq (.var 22) (.lit 0)) (.both (.eq (.var 12) (.lit 0))
    (.both (.eq (.var 13) (.var 21))
      (.either (.eq (.var 13) (.var 23)) (.eq (.var 13) (.var 24)))))

def forms25 : P :=
  .both (.eq (.var 22) (.lit 1)) (.both (.eq (.var 13) (.var 8))
    (.either (.both (.eq (.var 12) (.var 23)) (.eq (.var 21) (.var 25)))
      (.both (.eq (.var 12) (.var 24)) (.eq (.var 21) (.var 26)))))

private def front : P → P
  | .either p _ => p
  | p => p

private def tail : P → P
  | .either _ q => q
  | q => q

theorem request (A : Base Γ) (h : Read Γ X Y Z W (Pattern.logical 25) (f 10))
    (tag : Pf Γ (numeralF (f 5) 25) 0)
    (nt : AddSeed.Pf Γ (number (f 5)) 0) (np : AddSeed.Pf Γ (number (f 10)) 48)
    (choice : Fits Γ (queryStage.view (querySlots f L O l D M c a o x y X Y Z W)
      (.either terms25 forms25)) (2^230+256)) :
    Fits Γ (queryStage.view (querySlots f L O l D M c a o x y X Y Z W) Inst.ask) (2^231) := by
  let σ := querySlots f L O l D M c a o x y X Y Z W
  have first : Fits Γ (queryStage.view σ (.eq (.var 7) (.lit 25))) (2^230) :=
    Tree.checkVar (t:=queryStage) (j:=7) (k:=0) A
      ⟨.there (.there (.there (.there (.there (.there (.there (.there
        (.there (.there (.there .here)))))))))),rfl,rfl⟩ (AddSeed.pad nt (by decide))
      (.lit (AddSeed.pad nt (by decide)) (by decide) tag.arithmetic) (by decide)
  obtain ⟨_,_,_,_,_,_,_,_,data⟩ := replay h
  have test : Fits Γ (queryStage.view σ (.eq (.var 10) pattern25)) (2^230) :=
    data.check A np
  have ask := Stage.both first (Stage.both test choice)
  exact (Stage.right (front Inst.ask) (Stage.right (front (tail Inst.ask))
    (Stage.right (front (tail (tail Inst.ask))) ask))).pad (by decide)

private theorem same {σ : Fin 20 → Fin n} {j k : Nat} (A : Base Γ)
    (h : ∃ i, queryStage.reg j = .bvar i ∧ σ (queryStage.slots.bound i) = x)
    (e : ∃ i, queryStage.reg k = .bvar i ∧ σ (queryStage.slots.bound i) = x)
    (nx : AddSeed.Pf Γ (number x) 48) :
    Fits Γ (queryStage.view σ (.eq (.var j) (.var k))) (2^230) :=
  Tree.checkVar (t:=queryStage) (j:=j) (k:=0) A h
    (AddSeed.pad nx (by decide)) (.reg e (AddSeed.pad nx (by decide))) (by decide)

theorem askTerm (A : Base Γ) (h : Read Γ X Y Z W (Pattern.logical 25) (f 10))
    (tag : Pf Γ (numeralF (f 5) 25) 0)
    (nt : AddSeed.Pf Γ (number (f 5)) 0) (np : AddSeed.Pf Γ (number (f 10)) 48)
    (no : AddSeed.Pf Γ (number o) 512) (lit : AddSeed.Pf Γ (numeralF o 0) 24)
    (sel : x = X ∨ x = Y) :
    Fits Γ (queryStage.view (querySlots f L O l D M c o o x x X Y Z W) Inst.ask) (2^231) := by
  refine request A h tag nt np ?_
  let σ := querySlots f L O l D M c o o x x X Y Z W
  obtain ⟨_,_,_,_,_,_,_,_,data⟩ := replay h
  have nx : AddSeed.Pf Γ (number x) 48 := by
    rcases sel with rfl|rfl
    · exact data.terms.left
    · exact data.terms.right
  have kind : Fits Γ (queryStage.view σ (.eq (.var 22) (.lit 0))) (2^230) :=
    Special.kindAt A (by decide) no lit
  have zero : Fits Γ (queryStage.view σ (.eq (.var 12) (.lit 0))) (2^230) :=
    Tree.checkVar (t:=queryStage) (j:=12) (k:=0) A
      ⟨.there (.there (.there (.there (.there (.there (.there .here)))))),rfl,rfl⟩
      no (.lit no (by decide) lit) (by decide)
  have dx : ∃ i, queryStage.reg 13 = .bvar i ∧ σ (queryStage.slots.bound i) = x :=
    ⟨.there (.there (.there (.there (.there .here)))),rfl,rfl⟩
  have test := same (k:=21) A dx ⟨.there (.there (.there (.there .here))),rfl,rfl⟩ nx
  have which : Fits Γ (queryStage.view σ
      (.either (.eq (.var 13) (.var 23)) (.eq (.var 13) (.var 24)))) (2^230+13) := by
    rcases sel with eq|eq
    · exact Stage.left _ (same (k:=23) A dx ⟨.there (.there (.there .here)),rfl,eq.symm⟩ nx)
    · exact (Stage.right _ (same (k:=24) A dx ⟨.there (.there .here),rfl,eq.symm⟩ nx)).pad (by decide)
  exact (Stage.left forms25 (Stage.both kind (Stage.both zero (Stage.both test which)))).pad (by decide)

theorem askForm (A : Base Γ) (h : Read Γ X Y Z W (Pattern.logical 25) (f 10))
    (tag : Pf Γ (numeralF (f 5) 25) 0)
    (nt : AddSeed.Pf Γ (number (f 5)) 0) (np : AddSeed.Pf Γ (number (f 10)) 48)
    (nu : AddSeed.Pf Γ (number (f 4)) 0)
    (no : AddSeed.Pf Γ (number o) 512) (lit : AddSeed.Pf Γ (numeralF o 1) 24)
    (sel : (x = X ∧ y = Z) ∨ (x = Y ∧ y = W)) :
    Fits Γ (queryStage.view (querySlots f L O l D M c x o (f 4) y X Y Z W) Inst.ask) (2^231) := by
  refine request A h tag nt np ?_
  let σ := querySlots f L O l D M c x o (f 4) y X Y Z W
  obtain ⟨_,_,_,_,_,_,_,_,data⟩ := replay h
  have kind : Fits Γ (queryStage.view σ (.eq (.var 22) (.lit 1))) (2^230) :=
    Special.kindAt A (by decide) no lit
  have dt : ∃ i, queryStage.reg 12 = .bvar i ∧ σ (queryStage.slots.bound i) = x :=
    ⟨.there (.there (.there (.there (.there (.there (.there .here)))))),rfl,rfl⟩
  have dy : ∃ i, queryStage.reg 21 = .bvar i ∧ σ (queryStage.slots.bound i) = y :=
    ⟨.there (.there (.there (.there .here))),rfl,rfl⟩
  have test : Fits Γ (queryStage.view σ (.eq (.var 13) (.var 8))) (2^230) :=
    same A ⟨.there (.there (.there (.there (.there .here)))),rfl,rfl⟩
      ⟨.there (.there (.there (.there (.there (.there (.there (.there
        (.there (.there .here))))))))),rfl,rfl⟩ (AddSeed.pad nu (by decide))
  have which : Fits Γ (queryStage.view σ
      (.either (.both (.eq (.var 12) (.var 23)) (.eq (.var 21) (.var 25)))
        (.both (.eq (.var 12) (.var 24)) (.eq (.var 21) (.var 26))))) (2^230+37) := by
    rcases sel with ⟨rfl,rfl⟩|⟨rfl,rfl⟩
    · exact Stage.left _ (Stage.both
        (same (k:=23) A dt ⟨.there (.there (.there .here)),rfl,rfl⟩ data.terms.left)
        (same (k:=25) A dy ⟨.there .here,rfl,rfl⟩ data.forms.left))
    · exact (Stage.right _ (Stage.both
        (same (k:=24) A dt ⟨.there (.there .here),rfl,rfl⟩ data.terms.right)
        (same (k:=26) A dy ⟨.here,rfl,rfl⟩ data.forms.right))).pad (by decide)
  exact (Stage.right terms25 (Stage.both kind (Stage.both test which))).pad (by decide)

end Q5Bounds.Frontend.SetProof.Row.Rejection.Probe.Logic.Equal
end
