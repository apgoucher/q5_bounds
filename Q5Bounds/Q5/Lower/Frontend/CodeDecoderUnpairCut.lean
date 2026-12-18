import Q5Bounds.Q5.Lower.Frontend.CodeDecoderUnpairShell

/-! # Induction on the output of a numerical pair

Separate the representable elements of one inductive set. The initial
and successor deductions make the separated set inductive, so the
definition of a number suffices even if the original set had extra
elements. No transitivity assumption on the set is needed.
-/
noncomputable section
namespace Q5Bounds.Frontend.SetProof.DecoderArithmetic.Unpair
open Q5Bounds.Q5.Lower
open LaverWA0 VonNeumannArithmetic
open Source.Forcing.Arithmetic (prodF)
open Source.Forcing.Arithmetic.Test (pairF)
open SetArithmetic (rename three)
open GraphKit (depth depth_and depth_rename depth_ex)
open AddSeed
variable {n d : Nat} {Γ : List (HF.Formula n)}
  {i j x y z t u X B : Fin n} {p q : HF.Formula n}

open AddAdvance (induct)
open Iteration (starts closed existsNext zeroMem stepMem)

def predicate : HF.Formula 5 := hit 0
def separation : HF.Formula 0 := RawSeparate.sepF predicate

def part (X i : Fin n) := andF (.mem i X) (hit i)
def row (X B i : Fin n) :=
  andF ((HF.Formula.mem i B).imp (part X i)) ((part X i).imp (.mem i B))
def subsetLaw (X B : Fin n) : HF.Formula n := .all (row X.succ B.succ 0)
def subset (X : Fin n) := ex (subsetLaw X.succ 0)

open CodeInduction
open private Line.rename_and Line.rename_number Line.rename_pair Line.rename_ex Line.rename_comp
  from Q5Bounds.Q5.Lower.Frontend.CodeLineTheory

variable {m : Nat}

theorem renRow (f : Fin n → Fin m) (X B i : Fin n) :
    rename f (row X B i) = row (f X) (f B) (f i) := by
  simp only [row,part,Line.rename_and,rename,renameHit]

theorem renLaw (f : Fin n → Fin m) (X B : Fin n) :
    rename f (subsetLaw X B) = subsetLaw (f X) (f B) := by
  rw [subsetLaw,rename,renRow]
  rfl

theorem raiseClosed {v : HF.Formula 0} (p : HF.Formula (n+1))
    (b : Pf Γ (Order.closed n v) d) :
    Pf (p :: Γ.map (rename Fin.succ)) (Order.closed (n+1) v) d := by
  have h := AddSeed.raise p b
  unfold Order.closed at h ⊢
  rw [Line.rename_comp,show (Fin.succ ∘ Fin.elim0 : Fin 0 → Fin (n+1)) = Fin.elim0
    from funext (fun i => i.elim0)] at h
  exact h

theorem subsetShape : separation = Atoms.Equation.closeFive (subset 0) := by
  unfold separation RawSeparate.sepF predicate
  rw [renameHit]
  rfl

theorem partDepth (X i : Fin n) : depth (part X i) = 156 := by
  rw [part,depth_and,depth,hitDepth]
  rfl

theorem rowDepth (X B i : Fin n) : depth (row X B i) = 160 := by
  simp only [row,depth_and,depth,partDepth]
  rfl

theorem lawDepth (X B : Fin n) : depth (subsetLaw X B) = 161 := by
  rw [subsetLaw,depth,rowDepth]

theorem subDepth (X : Fin n) : depth (subset X) = 164 := by
  rw [subset,depth_ex,lawDepth]

theorem atSet (s : Order.closed n separation ∈ Γ) (X : Fin n) : Pf Γ (subset X) 10 := by
  rw [subsetShape] at s
  have r := Iteration.applyFive (k:=K) (p:=subset 0) s (by rw [price,subDepth]; decide) (fun _ => X)
  rw [subset,Line.rename_ex,renLaw] at r
  exact r

structure Cut (Γ : List (HF.Formula n)) (X B : Fin n) (d : Nat) : Prop where
  law : Pf Γ (subsetLaw X B) 0
  domain : Pf Γ (induct X) 0
  base : Pf Γ (Order.closed n first) d
  step : Pf Γ (Order.closed n nextF) d

theorem Cut.next (s : Cut Γ X B d) (p : HF.Formula (n+1)) :
    Cut (p :: Γ.map (rename Fin.succ)) X.succ B.succ d := by
  have l := AddSeed.raise p s.law
  rw [renLaw] at l
  exact ⟨l,AddSeed.raise p s.domain,raiseClosed p s.base,raiseClosed p s.step⟩

theorem Cut.atRow (a : Cut Γ X B d) (i : Fin n) : Pf Γ (row X B i) 2 := by
  have r := (a.law.allE i).enlarge (max_le le_rfl
    (show price (subsetLaw X B) ≤ K by rw [price,lawDepth]; decide)) le_rfl
  rw [renRow] at r
  exact r

theorem rowPrice (X B i : Fin n) : price (row X B i) ≤ K := by
  rw [price,rowDepth]
  decide

theorem partPrice (X i : Fin n) : price (part X i) ≤ K := by
  rw [price,partDepth]
  decide

theorem Cut.write (a : Cut Γ X B d) (m : Pf Γ (.mem i X) 24)
    (h : Pf Γ (hit i) (d+80)) : Pf Γ (.mem i B) (d+105) := by
  exact pad (ap ((a.atRow i).right (rowPrice ..)) (m.andI h (partPrice ..))) (by omega)

theorem Cut.read (a : Cut Γ X B d) (m : Pf Γ (.mem i B) 0) :
    Pf Γ (part X i) 27 :=
  ap ((a.atRow i).left (rowPrice ..)) m

theorem Cut.zero (a : Cut Γ X B d) (u : Pf Γ (zeroMem X i) 0) :
    Pf Γ (starts B) (d+141) := by
  have h : Pf Γ ((empty i).imp (hit i)) (d+2) := by
    have r := Deriv.specialiseBlock (n:=0) (m:=1) (ρ:=Fin.elim0)
      (p:=.imp (empty 0) (hit 0)) a.base (fun _ => i) (fun j => j.elim0)
      (by simp only [price,depth,hitDepth]; exact of_decide_eq_true rfl)
    rw [rename,renameHit] at r
    exact r
  have e := u.left (of_decide_eq_true rfl)
  have b := a.write (u.right (of_decide_eq_true rfl)) (pad (ap h e) (by omega))
  exact pad (Deriv.exI (p:=zeroMem B.succ 0) i
    (e.andI b (of_decide_eq_true rfl)) (of_decide_eq_true rfl)) (by omega)

theorem Cut.stepAt (a : Cut Γ X B d) (m : Pf Γ (.mem i B) 0)
    (u : Pf Γ (stepMem X i j) 0) : Pf Γ (existsNext B i) (d+141) := by
  have h : Pf Γ ((successor i j).imp ((hit i).imp (hit j))) (d+4) := by
    have r := Deriv.specialiseBlock (n:=0) (m:=2) (ρ:=Fin.elim0)
      (p:=.imp (successor 1 0) ((hit 1).imp (hit 0))) a.step
      (SetArithmetic.two j i) (fun k => k.elim0)
      (by simp only [price,depth,hitDepth]; exact of_decide_eq_true rfl)
    rw [rename,rename,renameHit,renameHit] at r
    exact r
  have e := u.left (of_decide_eq_true rfl)
  have p := (a.read m).right (partPrice ..)
  have b := a.write (u.right (of_decide_eq_true rfl)) (pad (ap (ap h e) p) (by omega))
  exact pad (Deriv.exI (p:=stepMem B.succ i.succ 0) j
    (e.andI b (of_decide_eq_true rfl)) (of_decide_eq_true rfl)) (by omega)

end Q5Bounds.Frontend.SetProof.DecoderArithmetic.Unpair
end
