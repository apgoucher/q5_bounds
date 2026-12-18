import Q5Bounds.Q5.Lower.Frontend.CodeRowReportProbe
import Q5Bounds.Q5.Lower.Frontend.CodeRowFlagBound

/-! # The exact arithmetic comparison in the rejection test

The compiler translates x < y into a numerical difference i and an
equality with x + S(i). Open and close the graph witnesses explicitly.
-/

noncomputable section
namespace Q5Bounds.Frontend.SetProof.Row.Rejection.Probe
open Q5Bounds.Q5.Lower
open LaverWA0 VonNeumannArithmetic
open CodeInduction
open MatrixEval (P Arg shift)
open MatrixEval.RejectPath
open MatrixEval.Limited (assign top)
open Item1IntrinsicQuantified (N)
open SetArithmetic (rename two three)
open GraphKit (depth depth_and depth_rename depth_ex)
open private Line.rename_ex Line.rename_and Line.rename_comp Line.rename_number Line.rename_num
  from Q5Bounds.Q5.Lower.Frontend.CodeLineTheory
variable {n m d e : Nat} {Γ : List (HF.Formula n)} {Δ : List (HF.Formula m)}
  {f : Fin n → Fin m} {x y i j u v a b c k l z p q r s t w o L Z X D M h : Fin n}

open DecoderArithmetic
open AddSeed (Pf get ap extra pad K)
open Values (carry room fit)
open Source.Forcing.Arithmetic.Test (numeralF)
open private Line.rename_plus from Q5Bounds.Q5.Lower.Frontend.CodeLineTheory
open private Unpair.plusDepth from Q5Bounds.Q5.Lower.Frontend.CodeDecoderUnpairIntro

def suc (x y : Fin n) := ex (andF (.eq 0 x.succ) (successor 0 y.succ))

def addS (x i z : Fin n) :=
  ex (ex (andF (.eq 1 x.succ.succ) (andF (suc i.succ.succ 0) (plus 1 0 z.succ.succ))))

def cmp (x : Fin n) (R : HF.Formula (n+2)) :=
  ex (andF (number 0) (ex (andF (addS x.succ.succ 1 0) R)))

def ltAt (x y : Fin n) := cmp x (.eq 0 y.succ.succ)

theorem sucMap (f : Fin n → Fin m) (x y : Fin n) :
    rename f (suc x y) = suc (f x) (f y) := rfl

theorem addSMap (f : Fin n → Fin m) (x i z : Fin n) :
    rename f (addS x i z) = addS (f x) (f i) (f z) := by
  rw [addS,Line.rename_ex,Line.rename_ex,Line.rename_and,Line.rename_and,sucMap,Line.rename_plus]
  rfl

theorem ltAtMap (f : Fin n → Fin m) (x y : Fin n) :
    rename f (ltAt x y) = ltAt (f x) (f y) := by
  rw [ltAt,cmp,Line.rename_ex,Line.rename_and,Line.rename_number,Line.rename_ex,
    Line.rename_and,addSMap]
  rfl

theorem ltSize (x y : Fin n) : depth (ltAt x y) ≤ 200 := by
  simp only [ltAt,cmp,addS,depth_ex,depth_and,Unpair.plusDepth]
  exact of_decide_eq_true rfl

theorem sucMake (E : AddSeed.Env Γ) (s : Pf Γ (successor x y) 24) :
    Pf Γ (suc x y) 60 := by
  apply Deriv.exI x _ (of_decide_eq_true rfl)
  exact (E.refl x).andI s (of_decide_eq_true rfl)

theorem addMake (E : AddSeed.Env Γ) (s : Pf Γ (successor i t) 24)
    (a : Pf Γ (plus x t y) 24) : Pf Γ (addS x i y) 132 := by
  have b : Build Γ (addS x i y) AddSeed.K 132 := by
    apply Build.two (d:=108) x t
    rw [Line.rename_and,Line.rename_and,sucMap,Line.rename_plus]
    exact (done (E.refl x)).and ((done (sucMake E s)).and (done a))
  apply b
  apply fit
  simp only [addS,depth_ex,depth_and,Unpair.plusDepth]
  exact of_decide_eq_true rfl

theorem ltFrom (A : Commutative.Facts Γ) (nx : Pf Γ (number x) 512)
    (ny : Pf Γ (number y) 512) (h : Pf Γ (.mem x y) 48) :
    Pf Γ (ltAt x y) (2^220) := by
  have g := Difference.forward A.data A.difference nx ny h
  refine pad (Difference.takeGap (p:=ltAt x y) (e:=204) g (ltSize ..) ?_) (by decide)
  intro m Δ f j i t ni s a
  rw [ltAtMap]
  have E := (A.map j).data.basis.env
  have b : Build Δ (ltAt (f x) (f y)) AddSeed.K 204 := by
    apply Build.one (d:=192) i
    rw [Line.rename_and,Line.rename_number,Line.rename_ex,Line.rename_and,addSMap]
    refine Build.and (e:=168) (done ni) ?_
    apply Build.one (d:=156) (f y)
    rw [Line.rename_and,addSMap]
    exact (done (addMake E s a)).and (done (E.refl (f y)))
  exact b (fit ((ltSize ..).trans (by decide)))

end Q5Bounds.Frontend.SetProof.Row.Rejection.Probe
end
