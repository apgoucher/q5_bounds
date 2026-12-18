import Q5Bounds.Q5.Lower.Frontend.CodeRowUnaryScan

/-! # One separation predicate for each direction of arity change

Use the same four-place numerical address as the substitution scanner.
The only nontrivial requirements concern term and formula rows. The
three auxiliary kinds are unrestricted for these two rules.
-/
noncomputable section
namespace Q5Bounds.Frontend.SetProof.Row.Unary.Alignment.Finite
open Q5Bounds.Q5.Lower
open CodeInduction
open LaverWA0 VonNeumannArithmetic
open Q5Bounds.Choice.SetForcing
open Source.Forcing
open SetArithmetic (rename)
open GraphKit (depth depth_and)
open Rejection.Probe.Logic.Special.Alignment (index indexMap indexSize)
open private Line.rename_and from Q5Bounds.Q5.Lower.Frontend.CodeLineTheory

variable {n m : Nat} {i U T D N : Fin n} {head form : Bool}

def atIndex (head form : Bool) (i U T D N : Fin n) : HF.Formula n :=
  .all (.all (.all (.imp (index (if form then 1 else 0) i.succ.succ.succ 2 1 0)
    (scannedRow head form U.succ.succ.succ T.succ.succ.succ D.succ.succ.succ
      N.succ.succ.succ 2 1 0))))

def member (head : Bool) (i U T D N : Fin n) :=
  andF (atIndex head false i U T D N) (atIndex head true i U T D N)

def code (head : Bool) : HF.Formula 5 := member head 0 1 2 3 4

theorem atIndexMap (g : Fin n → Fin m) :
    rename g (atIndex head form i U T D N) =
      atIndex head form (g i) (g U) (g T) (g D) (g N) := by
  simp only [atIndex,rename,indexMap,scannedRowMap]
  rfl

theorem memberMap (g : Fin n → Fin m) :
    rename g (member head i U T D N) = member head (g i) (g U) (g T) (g D) (g N) := by
  simp only [member,Line.rename_and,atIndexMap]

theorem testCode (head : Bool) (i U T D N : Fin n) :
    Strong.test (code head) (Decoder.four U T D N) i = member head i U T D N := by
  rw [Strong.test,code,memberMap]
  rfl

theorem atIndexSize (head form : Bool) (i U T D N : Fin n) :
    depth (atIndex head form i U T D N) ≤ 205 := by
  have q := indexSize (j:=if form then 1 else 0) (by split <;> decide) i.succ.succ.succ 2 1 0
  have p := scannedRowSize head form U.succ.succ.succ T.succ.succ.succ D.succ.succ.succ
    N.succ.succ.succ 2 1 0
  simp only [atIndex,depth]
  omega

theorem memberSize (head : Bool) (i U T D N : Fin n) :
    depth (member head i U T D N) ≤ 210 := by
  have a := atIndexSize head false i U T D N
  have b := atIndexSize head true i U T D N
  rw [member,depth_and]
  omega

theorem codeSize (head : Bool) : depth (code head) ≤ 210 := memberSize ..

end Q5Bounds.Frontend.SetProof.Row.Unary.Alignment.Finite
end
