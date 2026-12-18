import Q5Bounds.Q5.Lower.Frontend.CodeRowShiftMatch
import Q5Bounds.Q5.Lower.Frontend.CodeRowLogicReflCode

/-! # Semantic rows of the unary scanner

The scanner always reads codes in syntax order. Strengthening instead
uses the right code as the left argument to the semantic comparison.
Both reads of a term use the same two stacks. For the reverse direction
exchange their positions in the relation as well as the codes.
-/
noncomputable section

namespace Q5Bounds.Frontend.SetProof.Row.Unary.Alignment
open Q5Bounds.Q5.Lower
open CodeInduction
open LaverWA0 VonNeumannArithmetic
open SetArithmetic (rename)
open Strong (Pf)
open GraphKit (depth)

variable {n m d : Nat} {Γ : List (HF.Formula n)} {T N z x y U D : Fin n}
    {head formula : Bool}

/-- In tag 29 the source of the syntactic transformation is the child.
In tag 30 it is the parent. Always put the child on the left of the
semantic comparison, where the source stack has the extra free port. -/
def scanned (head formula : Bool) (U T D N z x y : Fin n) :=
  if head then matching true formula U T D N z x y
  else matching false formula U T D N z y x

theorem scannedMap (f : Fin n → Fin m) :
    rename f (scanned head formula U T D N z x y) =
      scanned head formula (f U) (f T) (f D) (f N) (f z) (f x) (f y) := by
  cases head
  · exact matchingMap f (head:=false)
  exact matchingMap f (head:=true)

theorem scannedSize (head formula : Bool) (U T D N z x y : Fin n) :
    depth (scanned head formula U T D N z x y) ≤ 1503 := by
  cases head
  · exact rowSize formula U T D y x (R:=matchingTwo false U T N z)
      ((matchingSize ..).trans (by decide))
  exact rowSize formula U T D x y (R:=matchingTwo true U T N z)
    ((matchingSize ..).trans (by decide))

open Rejection.Probe.Logic.Special.Alignment (tagSmall)
open Propositional (law)
open GraphKit (depth_and)

def reverseMatch (head : Bool) (U T D N z a b : Fin n) :=
  row false U T D b a (matchingAt head U.succ.succ T.succ.succ N.succ.succ z.succ.succ 0 1)

def scannedBoth (head : Bool) (U T D N z a b : Fin n) :=
  andF (scanned head false U T D N z a b)
    (if head then reverseMatch true U T D N z a b else reverseMatch false U T D N z b a)

def scannedRow (head form : Bool) (U T D N z a b : Fin n) :=
  if form then scanned head true U T D N z a b else scannedBoth head U T D N z a b

theorem reverseMatchMap (f : Fin n → Fin m) :
    rename f (reverseMatch head U T D N z x y) =
      reverseMatch head (f U) (f T) (f D) (f N) (f z) (f x) (f y) := by
  rw [reverseMatch,row,rename,rename,rename,matchingAtMap,answerMap]
  rfl

open private Line.rename_and from Q5Bounds.Q5.Lower.Frontend.CodeLineTheory

theorem scannedBothMap (f : Fin n → Fin m) :
    rename f (scannedBoth head U T D N z x y) =
      scannedBoth head (f U) (f T) (f D) (f N) (f z) (f x) (f y) := by
  cases head <;>
    simp only [scannedBoth,Line.rename_and,scannedMap,Bool.false_eq_true,↓reduceIte,reverseMatchMap]

theorem scannedRowMap (f : Fin n → Fin m) :
    rename f (scannedRow head formula U T D N z x y) =
      scannedRow head formula (f U) (f T) (f D) (f N) (f z) (f x) (f y) := by
  cases formula
  · exact scannedBothMap f
  exact scannedMap f

private theorem portSmall (k j : Nat) (hk : k ≤ 1) (hj : j ≤ 1) (T s t i z : Fin n) :
    depth (port k j T s t i z) ≤ 154 := by
  have := tagSmall k hk 1 i.succ.succ
  have := tagSmall j hj 0 z.succ.succ
  simp only [port,depth,equalSize]
  omega

private theorem slotsSmall (head : Bool) (U T N z s t : Fin n) :
    depth (matchingAt head U T N z s t) ≤ 190 := by
  have a := portSmall 0 0 (by decide) (by decide) T.succ s.succ t.succ 0 0
  have b := portSmall 1 0 (by decide) (by decide) T.succ s.succ t.succ 0 z.succ
  have c := portSmall 1 1 (by decide) (by decide)
    T.succ.succ s.succ.succ t.succ.succ 0 1
  have zi {m : Nat} (x : Fin m) : depth (empty x) = 2 := rfl
  have si {m : Nat} (x y : Fin m) : depth (successor x y) = 7 := rfl
  cases head <;>
    simp only [matchingAt,headSlot,Bool.false_eq_true,↓reduceIte,oldFree,oldHead,oldBound,
      depth_and,depth,DecoderLookup.numberDepth,zi,si] <;> omega

private theorem tight (head formula : Bool) (U T D N z x y : Fin n) :
    depth (scanned head formula U T D N z x y) ≤ 197 := by
  have sz := slotsSmall head U.succ.succ T.succ.succ N.succ.succ z.succ.succ 1 0
  cases head <;> cases formula <;>
    simp only [scanned,Bool.false_eq_true,↓reduceIte,matching,matchingTwo,row,answer,
      law,depth_and,depth,equalSize,MP.satDepth] <;> omega

theorem reverseMatchSize (head : Bool) (U T D N z x y : Fin n) :
    depth (reverseMatch head U T D N z x y) ≤ 197 := by
  have sz := slotsSmall head U.succ.succ T.succ.succ N.succ.succ z.succ.succ 0 1
  simp only [reverseMatch,row,answer,Bool.false_eq_true,↓reduceIte,depth,equalSize]
  omega

theorem scannedBothSize (head : Bool) (U T D N z x y : Fin n) :
    depth (scannedBoth head U T D N z x y) ≤ 201 := by
  have u := tight head false U T D N z x y
  cases head
  · have := reverseMatchSize false U T D N z y x
    simp only [scannedBoth,Bool.false_eq_true,↓reduceIte,depth_and]
    omega
  have := reverseMatchSize true U T D N z x y
  simp only [scannedBoth,↓reduceIte,depth_and]
  omega

theorem scannedRowSize (head formula : Bool) (U T D N z x y : Fin n) :
    depth (scannedRow head formula U T D N z x y) ≤ 201 := by
  cases formula
  · exact scannedBothSize ..
  exact (tight head true U T D N z x y).trans (by decide)

end Q5Bounds.Frontend.SetProof.Row.Unary.Alignment
end
