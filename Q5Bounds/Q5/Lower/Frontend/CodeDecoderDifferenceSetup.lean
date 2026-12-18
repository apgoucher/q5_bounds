import Q5Bounds.Q5.Lower.Frontend.CodeDecoderExchange

/-! # A single Separation instance for comparison and positive differences

The first conjunct describes an arbitrary initial sum. The second
supplies a positive difference and subset inclusion when the fixed
argument belongs to the index. -/
noncomputable section
namespace Q5Bounds.Frontend.SetProof.DecoderArithmetic.Difference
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
    {x y z w a b i j t u v r s : Fin n}
open private Unpair.plusDepth Unpair.prodDepth from Q5Bounds.Q5.Lower.Frontend.CodeDecoderUnpairIntro
open Unpair (before plusMap plusNumber left right splitAt)

def tail (x i n' : Fin n) :=
  ex (andF (successor n'.succ 0) (plus x.succ 0 i.succ))

def gap (x i : Fin n) :=
  ex (andF (number 0) (tail x.succ i.succ 0))

def below (x i : Fin n) := HF.Formula.all (.imp (.mem 0 x.succ) (.mem 0 i.succ))
def positive (x i : Fin n) := andF (gap x i) (below x i)
def sum (x i : Fin n) := ex (andF (plus x.succ i.succ 0) (before x.succ 0))
def point (x i : Fin n) := andF (sum x i) ((HF.Formula.mem x i).imp (positive x i))

def separation := Values.sep (point 1 0)
abbrev Ind (Γ : List (HF.Formula n)) := Order.closed n separation ∈ Γ

theorem gapMap (f : Fin n → Fin m) (x i : Fin n) :
    rename f (gap x i) = gap (f x) (f i) := by
  simp only [gap,tail,Line.rename_ex,Line.rename_and,Line.rename_number,Line.rename_plus]
  rfl

theorem posMap (f : Fin n → Fin m) (x i : Fin n) :
    rename f (positive x i) = positive (f x) (f i) := by
  rw [positive,Line.rename_and,gapMap]; rfl

theorem sumMap (f : Fin n → Fin m) (x i : Fin n) :
    rename f (sum x i) = sum (f x) (f i) := by
  rw [sum,Line.rename_ex,Line.rename_and,Line.rename_plus]; rfl

theorem pointMap (f : Fin n → Fin m) (x i : Fin n) :
    rename f (point x i) = point (f x) (f i) := by
  rw [point,Line.rename_and,sumMap,rename,posMap]; rfl

theorem testAt (x i : Fin n) :
    Values.test (point 1 0) x i = point x i := by
  rw [Values.test,pointMap]
  rfl

theorem gapSize (x i : Fin n) : depth (gap x i) ≤ 120 := by
  simp only [gap,tail,depth_ex,depth_and,AddAdvance.numDepth,AddAdvance.succDepth,Unpair.plusDepth]
  decide

theorem posSize (x i : Fin n) : depth (positive x i) ≤ 130 := by
  have q := gapSize x i
  rw [positive,depth_and,show depth (below x i) = 2 from rfl]
  omega

theorem sumSize (x i : Fin n) : depth (sum x i) ≤ 100 := by
  rw [sum,depth_ex,depth_and,Unpair.plusDepth,show depth (before x.succ 0) = 2 from rfl]
  decide

theorem pointSize (x i : Fin n) : depth (point x i) ≤ 140 := by
  have u := sumSize x i
  have v := posSize x i
  rw [point,depth_and,depth,depth]
  omega

theorem small : depth (Values.test (point 1 0) (1 : Fin 5) 0) ≤ 210 := by
  rw [testAt]
  exact (pointSize ..).trans (by decide)

end Q5Bounds.Frontend.SetProof.DecoderArithmetic.Difference
end
