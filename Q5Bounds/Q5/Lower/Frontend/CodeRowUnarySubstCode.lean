import Q5Bounds.Q5.Lower.Frontend.CodeRowUnarySubstAlign
import Q5Bounds.Q5.Lower.Frontend.CodeRowLogicReflCode

/-! # All five free-substitution families in one separation instance

The fourth parameter is the Cantor pair of the premise arity and the
substitution vector. The term and formula fields use the entire pair.
The three other families describe vector lookup, stability of the
term under free-variable agreement, and validity of the vector.
-/
noncomputable section
namespace Q5Bounds.Frontend.SetProof.Row.Unary.Subst.Finite
open Q5Bounds.Q5.Lower
open LaverWA0 VonNeumannArithmetic
open CodeInduction Source.Forcing
open Source.Forcing.Arithmetic.Test (pairF tagged)
open Source.Forcing.Arithmetic.Test.Terms.Vector (getF)
open SetArithmetic (rename)
open GraphKit (depth depth_and depth_ex)
open Row.Rejection.Probe.Logic.Special.Alignment (index indexMap indexSizeUpTo)
open private Line.rename_and Line.rename_pair from Q5Bounds.Q5.Lower.Frontend.CodeLineTheory
variable {n m j : Nat} {i U T D N v z x y p : Fin n}

def field (j : Nat) (U T D N v z x y : Fin n) :=
  match j with
  | 0 => Subst.compare false U T D N v z x y
  | 1 => Subst.compare true U T D N v z x y
  | 2 => getF z x y
  | 3 => stable U T x
  | _ => valid U T z x

def atIndex (j : Nat) (i U T D N v : Fin n) : HF.Formula n :=
  .all (.all (.all (.imp (index j i.succ.succ.succ 2 1 0)
    (field j U.succ.succ.succ T.succ.succ.succ D.succ.succ.succ N.succ.succ.succ
      v.succ.succ.succ 2 1 0))))

def fields (i U T D N v : Fin n) :=
  andF (atIndex 1 i U T D N v)
    (andF (atIndex 0 i U T D N v)
      (andF (atIndex 4 i U T D N v)
        (andF (atIndex 2 i U T D N v) (atIndex 3 i U T D N v))))

def member (i U T D p : Fin n) : HF.Formula n :=
  .all (.all (.imp (pairF 1 0 p.succ.succ)
    (fields i.succ.succ U.succ.succ T.succ.succ D.succ.succ 1 0)))

def code : HF.Formula 5 := member 0 1 2 3 4

theorem fieldMap (f : Fin n → Fin m) :
    rename f (field j U T D N v z x y) =
      field j (f U) (f T) (f D) (f N) (f v) (f z) (f x) (f y) := by
  match j with
  | 0 => exact compareMap (formula:=false) f
  | 1 => exact compareMap (formula:=true) f
  | 2 => exact getMap f
  | 3 => exact stableMap f
  | _+4 => exact validMap f

theorem atIndexMap (f : Fin n → Fin m) :
    rename f (atIndex j i U T D N v) =
      atIndex j (f i) (f U) (f T) (f D) (f N) (f v) := by
  simp only [atIndex,rename,indexMap,fieldMap]
  rfl

theorem fieldsMap (f : Fin n → Fin m) :
    rename f (fields i U T D N v) = fields (f i) (f U) (f T) (f D) (f N) (f v) := by
  simp only [fields,Line.rename_and,atIndexMap]

theorem memberMap (f : Fin n → Fin m) :
    rename f (member i U T D p) = member (f i) (f U) (f T) (f D) (f p) := by
  simp only [member,rename,Line.rename_pair,fieldsMap]
  rfl

theorem testCode (i U T D p : Fin n) :
    Strong.test code (Decoder.four U T D p) i = member i U T D p := by
  rw [Strong.test,code,memberMap]
  rfl

def height : Nat → Nat
  | 0 | 1 => 196
  | 2 => 178
  | 3 => 165
  | _ => 191

theorem fieldSize (j : Nat) (U T D N v z x y : Fin n) :
    depth (field j U T D N v z x y) ≤ height j := by
  match j with
  | 0 => exact compareSize false U T D N v z x y
  | 1 => exact compareSize true U T D N v z x y
  | 2 => exact getSize z x y
  | 3 => exact stableSize U T x
  | _+4 => exact validSize U T z x

theorem atIndexSize (hj : j ≤ 4) (i U T D N v : Fin n) :
    depth (atIndex j i U T D N v) ≤ max 180 (height j) + 4 := by
  have := indexSizeUpTo hj i.succ.succ.succ 2 1 0
  have := fieldSize j U.succ.succ.succ T.succ.succ.succ D.succ.succ.succ
    N.succ.succ.succ v.succ.succ.succ 2 1 0
  simp only [atIndex,depth]
  omega

theorem fieldsSize (i U T D N v : Fin n) : depth (fields i U T D N v) ≤ 205 := by
  have t (j : Nat) (h : j ≤ 4) := atIndexSize h i U T D N v
  have a := t 0 (by decide)
  have b := t 1 (by decide)
  have c := t 2 (by decide)
  have d := t 3 (by decide)
  have e := t 4 (by decide)
  simp only [fields,depth_and,height] at a b c d e ⊢
  omega

theorem memberSize (i U T D p : Fin n) : depth (member i U T D p) ≤ 208 := by
  have := fieldsSize i.succ.succ U.succ.succ T.succ.succ D.succ.succ 1 0
  simp only [member,depth,MP.Tag.size]
  omega

theorem codeSize : depth code ≤ 210 := (memberSize ..).trans (by decide)

end Q5Bounds.Frontend.SetProof.Row.Unary.Subst.Finite
end
