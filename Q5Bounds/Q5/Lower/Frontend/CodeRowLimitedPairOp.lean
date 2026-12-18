import Q5Bounds.Q5.Lower.Frontend.CodeRowReportReverse
import Q5Bounds.Q5.Lower.Frontend.CodeRowReportSyntax

/-! # The two arithmetic branches of the bounded pair test -/
noncomputable section
namespace Q5Bounds.Frontend.SetProof.Row.Rejection.Probe
open Q5Bounds.Q5.Lower
open LaverWA0 VonNeumannArithmetic
open CodeInduction DecoderArithmetic
open Source.Forcing.Arithmetic (prodF)
open Source.Forcing.Arithmetic.Test (pairF)
open AddSeed (Pf get ap pad extra)
open Values (carry room fit)
open SetArithmetic (rename two three)
open GraphKit (depth depth_and depth_ex)
open MP.Witness.Reach.Pure (openTwo)
open private Line.rename_ex Line.rename_and Line.rename_prod Line.rename_plus
  from Q5Bounds.Q5.Lower.Frontend.CodeLineTheory
open private Unpair.prodDepth Unpair.plusDepth from Q5Bounds.Q5.Lower.Frontend.CodeDecoderUnpairIntro
variable {n m d : Nat} {Γ : List (HF.Formula n)} {Δ : List (HF.Formula m)}
  {f : Fin n → Fin m} {x y z a b c i j t u v k l : Fin n}

def sq (x z : Fin n) := ex (ex (andF (.eq 1 x.succ.succ)
  (andF (.eq 0 x.succ.succ) (prodF 1 0 z.succ.succ))))

def incSq (x y z : Fin n) := ex (ex (andF (sq x.succ.succ 1)
  (andF (.eq 0 y.succ.succ) (plus 1 0 z.succ.succ))))

def incTwice (x y z : Fin n) := ex (ex (andF (incSq x.succ.succ x.succ.succ 1)
  (andF (.eq 0 y.succ.succ) (plus 1 0 z.succ.succ))))

def lhs (x y z : Fin n) := ex (andF (incSq y.succ x.succ 0) (.eq 0 z.succ))
def rhsPair (x y z : Fin n) := ex (andF (incTwice x.succ y.succ 0) (.eq 0 z.succ))

def pairOp (x y z : Fin n) := andF ((ltAt x y).imp (lhs x y z))
  (((ltAt x y).imp .bot).imp (rhsPair x y z))

theorem sqMap (f : Fin n → Fin m) (x z : Fin n) :
    rename f (sq x z) = sq (f x) (f z) := by
  rw [sq,Line.rename_ex,Line.rename_ex,Line.rename_and,Line.rename_and,Line.rename_prod]; rfl

theorem incSqMap (f : Fin n → Fin m) (x y z : Fin n) :
    rename f (incSq x y z) = incSq (f x) (f y) (f z) := by
  rw [incSq,Line.rename_ex,Line.rename_ex,Line.rename_and,sqMap,Line.rename_and,Line.rename_plus]; rfl

theorem twiceMap (f : Fin n → Fin m) (x y z : Fin n) :
    rename f (incTwice x y z) = incTwice (f x) (f y) (f z) := by
  rw [incTwice,Line.rename_ex,Line.rename_ex,Line.rename_and,incSqMap,Line.rename_and,Line.rename_plus]; rfl

theorem lhsMap (f : Fin n → Fin m) (x y z : Fin n) :
    rename f (lhs x y z) = lhs (f x) (f y) (f z) := by
  rw [lhs,Line.rename_ex,Line.rename_and,incSqMap]; rfl

theorem rhsPairMap (f : Fin n → Fin m) (x y z : Fin n) :
    rename f (rhsPair x y z) = rhsPair (f x) (f y) (f z) := by
  rw [rhsPair,Line.rename_ex,Line.rename_and,twiceMap]; rfl

theorem pairOpMap (f : Fin n → Fin m) (x y z : Fin n) :
    rename f (pairOp x y z) = pairOp (f x) (f y) (f z) := by
  simp only [pairOp,Line.rename_and,rename,ltAtMap,lhsMap,rhsPairMap]

theorem pairOpSize (x y z : Fin n) : depth (pairOp x y z) ≤ 200 := by
  simp only [pairOp,lhs,rhsPair,incTwice,incSq,sq,ltAt,cmp,addS,suc,
    depth_and,depth_ex,Unpair.prodDepth,Unpair.plusDepth,AddAdvance.numDepth,AddAdvance.succDepth,depth]
  decide

end Q5Bounds.Frontend.SetProof.Row.Rejection.Probe
end
