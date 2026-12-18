import Q5Bounds.Q5.Lower.Frontend.CodeRowUnaryGeneralize
import Q5Bounds.Q5.Lower.Frontend.CodeGuardRewriteLookup
import Q5Bounds.Q5.Lower.Frontend.CodeSearchPairAdjoin

/-! # A graph witnessing a variable lookup

A reason for a row either reads the final graph, returns the head of a
stack or uses another row at the tail. The last case is the only one
whose type changes when the graph is enlarged.
-/
noncomputable section
namespace Q5Bounds.Frontend.SetProof.Row.Unary.Lookup
open Q5Bounds.Q5.Lower
open LaverWA0 VonNeumannArithmetic
open CodeInduction
open SetArithmetic (rename two three)
open GraphKit (depth depth_and depth_ex depth_rename)
open Strong (Pf get pad carry fit room ap extra)
open HistoryAgreement.Graph (Ground)
open GuardRewrite.Lookup (raw rawDepth)
open Rejection.Trail (Fits done)
open private Line.rename_and Line.rename_or Line.rename_ex Line.rename_comp
  from Q5Bounds.Q5.Lower.Frontend.CodeLineTheory
open Search.Reflection.Operation.Forward.Joint (adjoinF insertAt)
variable {n m d e : Nat} {Γ : List (HF.Formula n)} {Δ : List (HF.Formula m)}
    {f : Fin n → Fin m} {U g x a b s h t p v l : Fin n} {P Q R : HF.Formula n}

open private Q5Bounds.Frontend.Source.Forcing.Arithmetic.Test.Terms.nextVar
  Q5Bounds.Frontend.Source.Forcing.Arithmetic.Test.Terms.initial
  from Q5Bounds.Q5.Lower.Frontend.TermLookup

def first (a : Fin n) := rename (fun _ => a) (Q5Bounds.Frontend.Source.Forcing.Arithmetic.Test.Terms.initial (n:=1) 0)
def next (a b : Fin n) := rename (two a b) (Q5Bounds.Frontend.Source.Forcing.Arithmetic.Test.Terms.nextVar 0 1)
def head (x a h : Fin n) := andF (.eq x h) (first a)
def tail (g a t : Fin n) := ex (andF (next a.succ 0) (entry g.succ t.succ 0))
def view (g x a h t : Fin n) := orF (head x a h) (tail g a t)
def down (g x s a : Fin n) :=
  ex (ex (andF (ordered 1 0 s.succ.succ) (view g.succ.succ x.succ.succ a.succ.succ 1 0)))
def pair (s : Fin n) := ex (ex (ordered 1 0 s.succ.succ))
def base (x s a : Fin n) := andF ((pair s).imp .bot) (entry s a x)
def reason (g x s a : Fin n) := orF (base x s a) (down g x s a)
def history (g x : Fin n) :=
  HF.Formula.all (.all (.imp (entry g.succ.succ 1 0) (reason g.succ.succ x.succ.succ 1 0)))
def proofAt (g x s a : Fin n) := andF (entry g s a) (history g x)
def tailOut (x a t : Fin n) := ex (andF (next a.succ 0) (raw t.succ 0 x.succ))
def response (x a h t : Fin n) := orF (head x a h) (tailOut x a t)

theorem firstMap (f : Fin n → Fin m) (a : Fin n) : rename f (first a) = first (f a) := by
  rw [first,Line.rename_comp]; rfl

theorem nextMap (f : Fin n → Fin m) (a b : Fin n) :
    rename f (next a b) = next (f a) (f b) := by
  rw [next,Line.rename_comp,SetArithmetic.two_map]; rfl

theorem headMap (f : Fin n → Fin m) (x a h : Fin n) :
    rename f (head x a h) = head (f x) (f a) (f h) := by
  rw [head,Line.rename_and,rename,firstMap]; rfl

theorem tailMap (f : Fin n → Fin m) (g a t : Fin n) :
    rename f (tail g a t) = tail (f g) (f a) (f t) := by
  rw [tail,Line.rename_ex,Line.rename_and,nextMap,Order.renameEntry]; rfl

theorem viewMap (f : Fin n → Fin m) (g x a h t : Fin n) :
    rename f (view g x a h t) = view (f g) (f x) (f a) (f h) (f t) := by
  rw [view,Line.rename_or,headMap,tailMap]; rfl

theorem downMap (f : Fin n → Fin m) (g x s a : Fin n) :
    rename f (down g x s a) = down (f g) (f x) (f s) (f a) := by
  rw [down,Line.rename_ex,Line.rename_ex,Line.rename_and,Order.renameOrdered,viewMap]; rfl

theorem baseMap (f : Fin n → Fin m) (x s a : Fin n) :
    rename f (base x s a) = base (f x) (f s) (f a) := by
  rw [base,Line.rename_and,rename,Order.renameEntry]; rfl

theorem reasonMap (f : Fin n → Fin m) (g x s a : Fin n) :
    rename f (reason g x s a) = reason (f g) (f x) (f s) (f a) := by
  rw [reason,Line.rename_or,baseMap,downMap]; rfl

theorem historyMap (f : Fin n → Fin m) (g x : Fin n) :
    rename f (history g x) = history (f g) (f x) := by
  rw [history,rename,rename,rename,Order.renameEntry,reasonMap]; rfl

theorem proofMap (f : Fin n → Fin m) (g x s a : Fin n) :
    rename f (proofAt g x s a) = proofAt (f g) (f x) (f s) (f a) := by
  rw [proofAt,Line.rename_and,Order.renameEntry,historyMap]; rfl

theorem rawMap (f : Fin n → Fin m) (s a x : Fin n) :
    rename f (raw s a x) = raw (f s) (f a) (f x) := by
  rw [raw,Line.rename_comp,SetArithmetic.three_map]; rfl

theorem tailOutMap (f : Fin n → Fin m) (x a t : Fin n) :
    rename f (tailOut x a t) = tailOut (f x) (f a) (f t) := by
  rw [tailOut,Line.rename_ex,Line.rename_and,nextMap,rawMap]; rfl

theorem rawEq (s a x : Fin n) : raw s a x = ex (proofAt 0 x.succ s.succ a.succ) := by
  change rename (three s a x) (ex (proofAt 0 3 1 2)) = _
  rw [Line.rename_ex,proofMap]
  rfl

theorem responseMap (f : Fin n → Fin m) (x a h t : Fin n) :
    rename f (response x a h t) = response (f x) (f a) (f h) (f t) := by
  rw [response,Line.rename_or,headMap,tailOutMap]; rfl

end Q5Bounds.Frontend.SetProof.Row.Unary.Lookup
end
