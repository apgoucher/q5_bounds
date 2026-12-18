import Q5Bounds.Q5.Lower.Frontend.CodeRowUnaryLookupAssemble
import Q5Bounds.Q5.Lower.Frontend.CodeRowGateRejectLabel

/-! # A free variable is never the head of a bound stack -/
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
open DecoderLookup (entryDepth orderedDepth)
open Rejection.Trail.Native (casesAt)
open Source.Forcing.Arithmetic.Test (tagged pairF numeralF)
open MP.Tag (openTag mapTag)
open Rejection.Gate (Label)
open MP.Witness.Reach (Base)
open private Line.rename_pair Line.rename_num from Q5Bounds.Q5.Lower.Frontend.CodeLineTheory
open private Q5Bounds.Frontend.Source.Forcing.Arithmetic.Test.Terms.nextVar
  Q5Bounds.Frontend.Source.Forcing.Arithmetic.Test.Terms.initial
  from Q5Bounds.Q5.Lower.Frontend.TermLookup
variable {i j : Fin n}

theorem tagMap (f : Fin n → Fin m) (k : Nat) (a b : Fin n) :
    rename f (tagged k a b) = tagged k (f a) (f b) := by
  rw [tagged,Line.rename_ex,Line.rename_and,Line.rename_num,Line.rename_pair]
  rfl

def successorTag (a i : Fin n) :=
  ex (andF (successor i.succ 0) (tagged 0 a.succ 0))

def freeMove (a b i : Fin n) := andF (tagged 1 a i) (.eq a b)
def boundMove (a b i : Fin n) := andF (tagged 0 b i) (successorTag a i)
def eitherMove (a b i : Fin n) := orF (freeMove a b i) (boundMove a b i)

theorem firstEq (a : Fin n) :
    first a = ex (andF (empty 0) (tagged 0 a.succ 0)) := by
  rw [first,Q5Bounds.Frontend.Source.Forcing.Arithmetic.Test.Terms.initial,Line.rename_ex,
    Line.rename_and,tagMap]
  rfl

theorem nextEq (a b : Fin n) :
    next a b = ex (andF (number 0) (eitherMove a.succ b.succ 0)) := by
  unfold next Q5Bounds.Frontend.Source.Forcing.Arithmetic.Test.Terms.nextVar
  simp only [Line.rename_ex,Line.rename_and,Line.rename_or,tagMap]
  rfl

theorem eitherMap (f : Fin n → Fin m) (a b i : Fin n) :
    rename f (eitherMove a b i) = eitherMove (f a) (f b) (f i) := by
  unfold eitherMove freeMove boundMove successorTag
  simp only [Line.rename_or,Line.rename_and,Line.rename_ex,tagMap]
  rfl

theorem clashZero (L : Label Γ U a 1) (t : Pf Γ (tagged 0 a i) 48) :
    Pf Γ .bot (2^224+130048) := by
  refine openTag (p:=.bot) (e:=2^224+130000) (by decide) t (of_decide_eq_true rfl) ?_
  intro m Δ f i u v w
  exact L.deny i (by decide) (by decide) v w

theorem notFirst (L : Label Γ U a 1) (u : Pf Γ (first a) 24) :
    Pf Γ .bot (2^224+130096) := by
  rw [firstEq] at u
  let R := andF (empty 0) (tagged 0 a.succ 0)
  have k : Pf (R :: Γ.map (rename Fin.succ)) R 0 := get List.mem_cons_self
  have r : depth R ≤ 1000 := by
    have z : depth (numeralF (0 : Fin (n+2)) 0) ≤ 800 := Recognize.numeralSize (i:=0) (by decide) _
    rw [show R = andF (empty 0) (tagged 0 a.succ 0) from rfl,depth_and,tagged,depth_ex,depth_and,MP.Tag.size,show depth (empty (0 : Fin (n+1))) = 2 from rfl]
    omega
  exact u.exE (q:=.bot) (clashZero (i:=0) (L.map (Strong.bind Γ R))
    (pad (k.right (fit (r.trans (by decide)))) (by decide)))
    (room (by rw [depth_ex]; unfold R at r; omega)) (of_decide_eq_true rfl)

theorem stepped (L : Label Γ U a 1) (u : Pf Γ (successorTag a i) 24) :
    Pf Γ .bot (2^224+130096) := by
  let R := andF (successor i.succ 0) (tagged 0 a.succ 0)
  have k : Pf (R :: Γ.map (rename Fin.succ)) R 0 := get List.mem_cons_self
  have r : depth R ≤ 1000 := by
    have z : depth (numeralF (0 : Fin (n+2)) 0) ≤ 800 := Recognize.numeralSize (i:=0) (by decide) _
    unfold R
    rw [depth_and,tagged,depth_ex,depth_and,MP.Tag.size,show depth (successor i.succ 0) = 7 from rfl]
    omega
  exact u.exE (q:=.bot) (clashZero (i:=0) (L.map (Strong.bind Γ R))
    (pad (k.right (fit (r.trans (by decide)))) (by decide)))
    (room (by rw [depth_ex]; unfold R at r; omega)) (of_decide_eq_true rfl)

end Q5Bounds.Frontend.SetProof.Row.Unary.Lookup
end
