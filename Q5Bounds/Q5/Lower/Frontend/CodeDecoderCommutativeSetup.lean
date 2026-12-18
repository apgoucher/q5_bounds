import Q5Bounds.Q5.Lower.Frontend.CodeDecoderDifferenceRow

/-! # One induction for zero on the left and commutativity

The rightmost implication waits for the two left zero equations.
The middle implication supplies these equations when the parameter
is empty. The first field records a predecessor for positive indices.
-/
noncomputable section
namespace Q5Bounds.Frontend.SetProof.DecoderArithmetic.Commutative
open Q5Bounds.Q5.Lower
open LaverWA0 VonNeumannArithmetic
open CodeInduction
open Source.Forcing.Arithmetic (prodF)
open Source.Forcing.Arithmetic.Test (pairF)
open SetArithmetic (rename two three)
open GraphKit (depth depth_and depth_rename depth_ex)
open private Line.rename_ex Line.rename_and Line.rename_number Line.rename_plus
  Line.rename_prod Line.rename_pair Line.rename_comp
  from Q5Bounds.Q5.Lower.Frontend.CodeLineTheory
open AddSeed
open Values (Data carry closedMap bind room fit num succMap)
open AddAdvance (successorTest sameSucc congrFull)
variable {n m d e : Nat} {Γ : List (HF.Formula n)} {p q : HF.Formula n}
    {Δ : List (HF.Formula m)} {f : Fin n → Fin m}
    {x y z w a b i j t u v r s c : Fin n}
open private Unpair.plusDepth Unpair.prodDepth from Q5Bounds.Q5.Lower.Frontend.CodeDecoderUnpairIntro
open Unpair (before plusMap plusNumber left right splitAt)

open Unpair (prodMap sumZero advanceSum)
open Unpair.LeftProof (Compare AddInd)
open Values (rel renRel relMap)

def pred (i : Fin n) := ex (andF (number 0) (successor 0 i.succ))
def casesF (i : Fin n) := orF (empty i) (pred i)
def stage (i : Fin n) := andF (number i) (casesF i)
def zero (x i : Fin n) := andF (plus x i i) (prodF x i x)
def starts (x : Fin n) := HF.Formula.all (.imp (empty 0) (zero 0 x.succ))
def both (F : HF.Formula 3) (x i : Fin n) :=
  ex (andF (rel F x.succ i.succ 0) (rel F i.succ x.succ 0))
def agree (x i : Fin n) := andF (both symbols.add x i) (both symbols.mul x i)
def ifZero (x i : Fin n) := (empty x).imp (zero x i)
def ifReady (x i : Fin n) := (starts x).imp (agree x i)
def point (x i : Fin n) := andF (stage i) (andF (ifZero x i) (ifReady x i))

def separation := Values.sep (point 1 0)
abbrev Ind (Γ : List (HF.Formula n)) := Order.closed n separation ∈ Γ

theorem zeroMap (f : Fin n → Fin m) (x i : Fin n) :
    rename f (zero x i) = zero (f x) (f i) := by
  rw [zero,Line.rename_and,Line.rename_plus,Line.rename_prod,zero]

theorem startsMap (f : Fin n → Fin m) (x : Fin n) :
    rename f (starts x) = starts (f x) := by
  rw [starts,rename,rename,zeroMap]; rfl

theorem bothMap (f : Fin n → Fin m) (F : HF.Formula 3) (x i : Fin n) :
    rename f (both F x i) = both F (f x) (f i) := by
  rw [both,Line.rename_ex,Line.rename_and,renRel,renRel]; rfl

theorem pointMap (f : Fin n → Fin m) (x i : Fin n) :
    rename f (point x i) = point (f x) (f i) := by
  simp only [point,ifZero,ifReady,Line.rename_and,rename,zeroMap,startsMap,agree,bothMap]
  rfl

theorem testAt (x i : Fin n) : Values.test (point 1 0) x i = point x i := by
  rw [Values.test,pointMap];rfl

theorem casesDepth (i : Fin n) : depth (casesF i) ≤ 30 := by
  simp only [casesF,orF,pred,depth,depth_ex,depth_and,AddAdvance.numDepth,AddAdvance.succDepth]
  exact of_decide_eq_true rfl

theorem zeroDepth (x i : Fin n) : depth (zero x i) = 132 := by
  rw [zero,depth_and,Unpair.plusDepth,Unpair.prodDepth]; rfl

theorem startsDepth (x : Fin n) : depth (starts x) = 134 := by
  rw [starts,depth,depth,zeroDepth,AddAdvance.emptyDepth];rfl

theorem bothDepth (F : HF.Formula 3) (x i : Fin n) :
    depth (both F x i) = depth F + 6 := by
  simp only [both,depth_ex,depth_and,rel,depth_rename]
  omega

theorem sumDepth : depth symbols.add = 77 := by decide +kernel
theorem productDepth : depth symbols.mul = 129 := by decide +kernel

theorem agreeDepth (x i : Fin n) : depth (agree x i) = 138 := by
  simp only [agree,depth_and,bothDepth,sumDepth,productDepth];rfl

theorem implicationDepth (x i : Fin n) :
    depth (andF (ifZero x i) (ifReady x i)) = 142 := by
  simp only [depth_and,ifZero,ifReady,depth,AddAdvance.emptyDepth,zeroDepth,startsDepth,agreeDepth]
  rfl

theorem stageSize (i : Fin n) : depth (stage i) ≤ 33 := by
  have h := casesDepth i
  rw [stage,depth_and,AddAdvance.numDepth]
  omega

theorem pointDepth (x i : Fin n) : depth (point x i) = 145 := by
  have h := stageSize i
  rw [point,depth_and,implicationDepth]
  omega

theorem small : depth (Values.test (point 1 0) (1 : Fin 5) 0) ≤ 210 := by
  rw [testAt,pointDepth];decide

theorem takeStage (h : Pf Γ (point x i) 51) : Pf Γ (stage i) 75 :=
  h.left (by change price (point x i) ≤ K;rw [price,pointDepth];decide)

theorem takeZero (h : Pf Γ (point x i) d) : Pf Γ (ifZero x i) (d+48) :=
  (h.right (by change price (point x i) ≤ K;rw [price,pointDepth];decide)).left
    (by rw [price,implicationDepth];decide)

theorem takeReady (h : Pf Γ (point x i) d) : Pf Γ (ifReady x i) (d+48) :=
  (h.right (by change price (point x i) ≤ K;rw [price,pointDepth];decide)).right
    (by rw [price,implicationDepth];decide)

theorem combine (a : Pf Γ (stage i) d) (b : Pf Γ (ifZero x i) d)
    (c : Pf Γ (ifReady x i) d) : Pf Γ (point x i) (d+48) := by
  have g := b.andI c (by rw [price,implicationDepth];decide)
  exact pad (a.andI g (by change price (point x i) ≤ K;rw [price,pointDepth];decide)) (by omega)

end Q5Bounds.Frontend.SetProof.DecoderArithmetic.Commutative
end
