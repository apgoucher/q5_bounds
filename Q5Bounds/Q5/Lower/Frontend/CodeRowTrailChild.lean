import Q5Bounds.Q5.Lower.Frontend.CodeRowTrailSearch
import Q5Bounds.Q5.Lower.Frontend.CodeRowTrailDepth

/-! # Reconstruct a marked child from the decoded rule and its operands. -/
noncomputable section
namespace Q5Bounds.Frontend.SetProof.Row.Rejection.Trail
open Q5Bounds.Q5.Lower Q5Bounds.Theory
open LaverWA0 VonNeumannArithmetic
open YesMetaZFC.Logic FirstOrder
open CodeInduction
open MatrixEval (P Arg shift)
open MatrixEval.RejectPath
open MatrixEval.Limited (assign top)
open Item1IntrinsicQuantified (N)
open Item1SchemaChallenge (sig)
open SetArithmetic (rename Slots)
open GraphKit (depth depth_and depth_rename depth_ex)
open private Line.rename_ex Line.rename_and Line.rename_comp Line.rename_number Line.rename_or
  from Q5Bounds.Q5.Lower.Frontend.CodeLineTheory
open Strong (Pf K get pad ap extra)
variable {n m d e : Nat} {Γ : List (HF.Formula n)}
  {a b : HF.Formula n} {B : SortContext sig} {f : Fin m → Fin n}

open SetArithmetic (three)

variable {x L Z X l D M i h k v r b₀ : Fin n} {p : P}

namespace Loaded

def tag (a : Nat) : P := .eq (.var 7) (.lit a)
def directRule := P.both (.either (tag 29) (tag 30)) (flag 8)
def binaryRule := P.both (tag 28) (.either (flag 9) (flag 10))
def substRule := P.both (tag 31) (flag 10)
def pairRule := P.eq (.var 8) (MatrixEval.Coding.pair (.var 9) (.var 10))
def branch := P.both pairRule (.either binaryRule substRule)
def nestedRule := P.ex 9 (.ex 10 branch)

def loaded := ((point.push 6).push 7).push 8
def split := (loaded.push 9).push 10

variable {u : Stage B m} {x y : Fin n}

private theorem choose {q : P}
    (t : Pf Γ (u.view f p) d ∨ Pf Γ (u.view f q) d) :
    Fits Γ (u.view f (.either p q)) (d+13) := by
  rcases t with t | t
  · exact Stage.left q (done t)
  · exact (Stage.right p (done t)).pad (by omega)

private theorem commandSize (s : Fin 10 → Fin n) :
    depth (loaded.view s child) ≤ 2^245 := by
  have h : Prepared loaded :=
    (((((((Prepared.start.push 2).push 3).push 4).push 5).push 6).push 7).push 8)
  have e := childLocal
  unfold Local at e
  exact (h.bound ..).trans (by omega)

theorem direct
    (test : Pf Γ (Probe.bad (tag 29) L Z X l D M i h k v) d ∨
      Pf Γ (Probe.bad (tag 30) L Z X l D M i h k v) d)
    (hit : Pf Γ (Probe.bad (flag 8) L Z X l D M i h k v) d) :
    Pf Γ (Probe.bad child L Z X l D M i h k v) (d+50) := by
  let s := Probe.pack v k h i M D l L Z X
  have a := choose (u:=loaded) (f:=s) (p:=tag 29) (q:=tag 30) test
  have z := Stage.both (q:=flag 8) a (done hit)
  exact (Stage.left nestedRule z).pad (e:=d+50) (by omega) (commandSize s)

def after (p : P) (L Z X l D M i h k v x y : Fin n) :=
  split.view (Fin.cases y (Fin.cases x (Probe.pack v k h i M D l L Z X))) p

def Uses (Γ : List (HF.Formula n)) (s : Fin 12 → Fin n) (d : Nat) :=
  (Pf Γ (split.view s (tag 28)) d ∧
    (Pf Γ (split.view s (flag 9)) d ∨ Pf Γ (split.view s (flag 10)) d)) ∨
  (Pf Γ (split.view s (tag 31)) d ∧ Pf Γ (split.view s (flag 10)) d)

theorem Uses.rules {s : Fin 12 → Fin n} (g : Uses Γ s d) :
    Fits Γ (split.view s (.either binaryRule substRule)) (d+50) := by
  rcases g with ⟨a,b⟩ | ⟨a,b⟩
  · exact (Stage.left substRule (Stage.both (done a) (choose b))).pad (by omega)
  · exact (Stage.right binaryRule (Stage.both (done a) (done b))).pad (by omega)

theorem nested (sx : Small Γ L x d) (sy : Small Γ L y d)
    (pair : Pf Γ (after pairRule L Z X l D M i h k v x y) d)
    (g : Uses Γ (Fin.cases y (Fin.cases x (Probe.pack v k h i M D l L Z X))) d) :
    Pf Γ (Probe.bad child L Z X l D M i h k v) (d+196) := by
  let s := Probe.pack v k h i M D l L Z X
  have lim : loaded.Limit s L :=
    ((((onPath L Z X l D M).push i 5).push h 6).push k 7).push v 8
  have k := Stage.both (p:=pairRule) (done pair) g.rules
  have r := Stage.pick (j:=10) (p:=branch) (lim.push x 9) sy k
  have t := Stage.pick (j:=9) (p:=.ex 10 branch) lim sx r
  exact (Stage.right directRule t).pad (e:=d+196) (by omega) (commandSize s)

end Loaded

end Q5Bounds.Frontend.SetProof.Row.Rejection.Trail
end
