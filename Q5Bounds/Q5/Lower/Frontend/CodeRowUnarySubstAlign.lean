import Q5Bounds.Q5.Lower.Frontend.TermVector
import Q5Bounds.Q5.Lower.Frontend.CodeRowLogicReflApply

/-! # Free substitutions over arbitrary internal vectors

A vector is valid when it can supply a new assignment at each live stack.
Each slot obligation holds on every future stack agreeing on the free
variables. This extra quantifier keeps the same row valid under binders.
-/
noncomputable section
namespace Q5Bounds.Frontend.SetProof.Row.Unary.Subst
open Q5Bounds.Q5.Lower
open LaverWA0 VonNeumannArithmetic
open CodeInduction
open Source.Forcing.Arithmetic.Test (pairF numeralF tagged)
open Source.Forcing.Arithmetic.Test.Terms.Vector (getF whyF)
open SetArithmetic (rename)
open Strong (Pf get carry pad fit room ap)
open GraphKit (depth depth_and depth_ex)
open Rejection.Probe.Logic.Special.Alignment (same sameMap sameSize free freeMap freeSize
  bound boundMap boundSize payload payloadMap)
open private Line.rename_num Line.rename_pair Line.rename_number Line.rename_and Line.rename_ex
  Line.rename_or from Q5Bounds.Q5.Lower.Frontend.CodeLineTheory
open private Source.Forcing.Arithmetic.Test.binaryAt
  from Q5Bounds.Q5.Lower.Frontend.SatisfactionAtoms
variable {n m d e : Nat} {Γ : List (HF.Formula n)} {Δ : List (HF.Formula m)}
    {U T D N v i a w t s x y z g : Fin n} {formula : Bool}

def stable (U T a : Fin n) : HF.Formula n :=
  .all (.imp (.mem 0 U.succ) (.all (.imp (.mem 0 U.succ.succ)
    (.imp (free T.succ.succ 1 0) (same T.succ.succ 1 0 a.succ.succ a.succ.succ)))))

def supply (U T s t i w : Fin n) : HF.Formula n :=
  .all (.imp (number 0) (.imp (tagged 1 0 i.succ) (.all (.imp (.mem 0 U.succ.succ)
    (.imp (free T.succ.succ t.succ.succ 0)
      (same T.succ.succ s.succ.succ 0 1 w.succ.succ))))))

def settled (U T N v s t : Fin n) : HF.Formula n :=
  .all (.imp (number 0) (.imp (.mem 0 N.succ) (.all (.imp (number 0) (.imp (getF v.succ.succ 1 0)
    (supply U.succ.succ T.succ.succ s.succ.succ t.succ.succ 1 0))))))

def assign (U T N v t : Fin n) :=
  ex (andF (settled U.succ T.succ N.succ v.succ 0 t.succ) (.mem 0 U.succ))

def valid (U T N v : Fin n) : HF.Formula n :=
  .all (.imp (.mem 0 U.succ) (assign U.succ T.succ N.succ v.succ 0))

def aligned (U T N v z s t : Fin n) :=
  andF (settled U T N v s t) (andF (.mem s U) (andF (.mem t U) (bound T s t z)))

def compare (formula : Bool) (U T D N v z x y : Fin n) :=
  HF.Formula.all (.all (.imp
    (aligned U.succ.succ T.succ.succ N.succ.succ v.succ.succ z.succ.succ 1 0)
    (payload formula U.succ.succ T.succ.succ D.succ.succ 1 0 x.succ.succ y.succ.succ)))

theorem whyMap (f : Fin n → Fin m) :
    rename f (whyF g v i w) = whyF (f g) (f v) (f i) (f w) := by
  simp only [whyF,Source.Forcing.Arithmetic.Test.binaryAt,tagged,Line.rename_num,
    Line.rename_pair,Line.rename_number,Line.rename_ex,Line.rename_and,Line.rename_or,
    rename,Order.renameEntry]
  rfl

theorem getMap (f : Fin n → Fin m) :
    rename f (getF v i w) = getF (f v) (f i) (f w) := by
  simp only [getF,Line.rename_ex,Line.rename_and,Order.renameEntry,rename,
    Line.rename_number,whyMap]
  rfl

theorem stableMap (f : Fin n → Fin m) :
    rename f (stable U T a) = stable (f U) (f T) (f a) := by
  simp only [stable,rename,freeMap,sameMap]
  rfl

theorem supplyMap (f : Fin n → Fin m) :
    rename f (supply U T s t i w) = supply (f U) (f T) (f s) (f t) (f i) (f w) := by
  simp only [supply,rename,Line.rename_number,tagged,Line.rename_ex,Line.rename_and,Line.rename_num,
    Line.rename_pair,freeMap,sameMap]
  rfl

theorem settledMap (f : Fin n → Fin m) :
    rename f (settled U T N v s t) = settled (f U) (f T) (f N) (f v) (f s) (f t) := by
  simp only [settled,rename,Line.rename_number,getMap,supplyMap]
  rfl

theorem assignMap (f : Fin n → Fin m) :
    rename f (assign U T N v t) = assign (f U) (f T) (f N) (f v) (f t) := by
  rw [assign,Line.rename_ex,Line.rename_and,settledMap,rename]
  rfl

theorem validMap (f : Fin n → Fin m) :
    rename f (valid U T N v) = valid (f U) (f T) (f N) (f v) := by
  rw [valid,rename,rename,rename,assignMap]
  rfl

theorem alignedMap (f : Fin n → Fin m) :
    rename f (aligned U T N v z s t) = aligned (f U) (f T) (f N) (f v) (f z) (f s) (f t) := by
  simp only [aligned,Line.rename_and,settledMap,rename,boundMap]

theorem compareMap (f : Fin n → Fin m) :
    rename f (compare formula U T D N v z x y) =
      compare formula (f U) (f T) (f D) (f N) (f v) (f z) (f x) (f y) := by
  simp only [compare,rename,alignedMap,payloadMap]
  rfl

theorem taggedSize {j : Nat} (h : j ≤ 1) (a i : Fin n) : depth (tagged j a i) ≤ 147 := by
  rw [tagged,depth_ex,depth_and,MP.Tag.size]
  have := Rejection.Probe.literalSizeAll (0 : Fin (n+1)) j
  omega

theorem whySize (g v i w : Fin n) : depth (whyF g v i w) ≤ 167 := by
  have tag := taggedSize (j:=1) (by decide) v.succ.succ.succ 0
  have zi (k : Fin (n+2)) : depth (empty k) = 2 := rfl
  have su (a b : Fin (n+3)) : depth (successor a b) = 7 := rfl
  simp only [whyF,Source.Forcing.Arithmetic.Test.binaryAt,depth_ex,depth_and,
    DecoderLookup.orDepth,DecoderLookup.numberDepth,DecoderLookup.entryDepth,
    MP.Tag.size,depth,zi,su]
  omega

theorem getSize (v i w : Fin n) : depth (getF v i w) ≤ 178 := by
  have := whySize (2 : Fin (n+3)) 1 0 w.succ.succ.succ
  simp only [getF,depth_ex,depth_and,depth,DecoderLookup.entryDepth,DecoderLookup.numberDepth]
  omega

theorem stableSize (U T a : Fin n) : depth (stable U T a) ≤ 165 := by
  have := freeSize T.succ.succ 1 0
  simp only [stable,depth,sameSize]
  omega

theorem supplySize (U T s t i w : Fin n) : depth (supply U T s t i w) ≤ 166 := by
  have := freeSize T.succ.succ t.succ.succ 0
  have := taggedSize (j:=1) (by decide) 0 i.succ
  simp only [supply,depth,sameSize,DecoderLookup.numberDepth]
  omega

theorem settledSize (U T N v s t : Fin n) : depth (settled U T N v s t) ≤ 184 := by
  have := getSize v.succ.succ 1 0
  have := supplySize U.succ.succ T.succ.succ s.succ.succ t.succ.succ 1 0
  simp only [settled,depth,DecoderLookup.numberDepth]
  omega

theorem assignSize (U T N v t : Fin n) : depth (assign U T N v t) ≤ 189 := by
  have := settledSize U.succ T.succ N.succ v.succ 0 t.succ
  rw [assign,depth_ex,depth_and,depth]
  omega

theorem validSize (U T N v : Fin n) : depth (valid U T N v) ≤ 191 := by
  have := assignSize U.succ T.succ N.succ v.succ 0
  rw [valid,depth,depth,depth]
  omega

theorem alignedSize (U T N v z s t : Fin n) : depth (aligned U T N v z s t) ≤ 186 := by
  have := settledSize U T N v s t
  have := boundSize T s t z
  simp only [aligned,depth_and,depth]
  omega

theorem compareSize (formula : Bool) (U T D N v z x y : Fin n) :
    depth (compare formula U T D N v z x y) ≤ 196 := by
  have := alignedSize U.succ.succ T.succ.succ N.succ.succ v.succ.succ z.succ.succ 1 0
  unfold compare
  rw [depth,depth,depth]
  cases formula <;> simp only [payload,Bool.false_eq_true,↓reduceIte,Propositional.law,depth_and,
    depth,MP.satDepth,sameSize] <;> omega

end Q5Bounds.Frontend.SetProof.Row.Unary.Subst
end
