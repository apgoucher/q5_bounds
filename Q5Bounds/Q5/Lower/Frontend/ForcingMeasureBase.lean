import Q5Bounds.Choice.Relativize
import Q5Bounds.Q5.Lower.Frontend.CodeLineTheory
import Q5Bounds.Q5.Lower.Frontend.CodeSetProof
import Q5Bounds.Q5.Lower.GraphWitness

/-! # Fixed set formulas for the two reflections of a huge pair -/
noncomputable section
namespace Q5Bounds.Frontend.SetProof.Measure
open LaverWA0 VonNeumannArithmetic
open Q5Bounds.Q5.Lower
open Q5Bounds.Choice.Relativize (rel)
open Q5Bounds.Theory (ordinalFormula)
open SetArithmetic (two three rename)
open GraphKit (depth depth_and depth_ex depth_rename)
open CodeInduction
open private Line.rename_comp Line.rename_and Line.rename_ex
  from Q5Bounds.Q5.Lower.Frontend.CodeLineTheory

abbrev R := 4*2^220
abbrev Pr {n : Nat} (Γ : List (HF.Formula n)) (p : HF.Formula n) (d : Nat) :=
  Deriv Γ p R d

variable {n m : Nat}

def bigTest : HF.Formula 2 := Superhuge.hugeAt 0 1
def innerTest : HF.Formula 3 := rel bigTest 0 (two 1 2)
def ordTest : HF.Formula 2 := rel (ordinalFormula (0 : Fin 1)) 0 (fun _ => 1)

def big (a b : Fin n) := rename (two a b) bigTest
def inner (u a b : Fin n) := rename (three u a b) innerTest
def ord (u a : Fin n) := rename (two u a) ordTest

/-- Existential quantification in the literal relativization. -/
def ask (u : Fin n) (p : HF.Formula (n+1)) :=
  HF.Formula.imp (.all (.imp (.mem 0 u.succ) (.imp p .bot))) .bot

def firstRow (b k : Fin n) : HF.Formula (n+1) :=
  andF (.mem b.succ 0) (andF (.mem 0 k.succ) (big 0 k.succ))
def nextRow (g a k : Fin n) : HF.Formula (n+1) :=
  andF (.mem g.succ 0) (andF (.mem 0 k.succ) (big a.succ 0))

def cut (u k : Fin n) : HF.Formula n :=
  .all (.imp (.mem 0 u.succ) (.imp (ord u.succ 0) (.mem 0 k.succ)))
def low (u k : Fin n) : HF.Formula n :=
  .all (.imp (.mem 0 k.succ) (.mem 0 u.succ))
def down (u : Fin n) : HF.Formula n :=
  .all (.imp (.mem 0 u.succ) (.all (.imp (.mem 0 u.succ.succ)
    (.imp (big 1 0) (inner u.succ.succ 1 0)))))
def first (k l : Fin n) : HF.Formula n :=
  .all (.imp (.mem 0 k.succ) (.imp (ex (firstRow 0 l.succ)) (ex (firstRow 0 k.succ))))
def next (k l : Fin n) : HF.Formula n :=
  .all (.imp (.mem 0 k.succ) (.all (.imp (.mem 0 k.succ.succ)
    (.imp (ex (nextRow 1 0 l.succ.succ)) (ex (nextRow 1 0 k.succ.succ))))))

def inputs (u k l : Fin n) : List (HF.Formula n) :=
  [.mem k l, big k l, cut u k, low u k, down u, first k l, next k l]

def pick (u g a : Fin n) := andF (.mem g.succ 0) (inner u.succ a.succ 0)
def later (u a : Fin n) : HF.Formula n :=
  .all (.imp (.mem 0 u.succ) (.imp (ord u.succ 0) (ask u.succ (pick u.succ 0 a.succ))))
def choose (u b : Fin n) := andF (.mem b.succ 0) (later u.succ 0)
def conclusion (u : Fin n) : HF.Formula n :=
  .all (.imp (.mem 0 u.succ) (.imp (ord u.succ 0) (ask u.succ (choose u.succ 0))))

theorem conclusion_exact :
    conclusion (0 : Fin 1) = rel Superhuge.unbounded (0 : Fin 1) Fin.succ := by
  rfl

theorem relDepth {r : Nat} (p : HF.Formula r) (c : Fin n) (σ : Fin r → Fin n) :
    depth (rel p c σ) ≤ 2 * depth p := by
  induction p generalizing n with
  | bot | mem | eq => simp only [rel,depth]; omega
  | imp a b i j =>
    have h := i c σ
    have g := j c σ
    rw [rel,depth,depth]
    omega
  | all a i =>
    have h := i c.succ (Fin.cases 0 (Fin.succ ∘ σ))
    simp only [rel,depth]
    omega

theorem depthBig : depth bigTest ≤ 210 := by decide +kernel
theorem depthOrd : depth ordTest ≤ 80 := by decide +kernel
theorem depthInner : depth innerTest ≤ 420 :=
  (relDepth bigTest _ _).trans (Nat.mul_le_mul_left 2 depthBig)

theorem atBig (f : Fin n → Fin m) (a b : Fin n) : rename f (big a b) = big (f a) (f b) := by
  rw [big,Line.rename_comp,SetArithmetic.two_map]; rfl
theorem atInner (f : Fin n → Fin m) (u a b : Fin n) :
    rename f (inner u a b) = inner (f u) (f a) (f b) := by
  rw [inner,Line.rename_comp,SetArithmetic.three_map]; rfl
theorem atOrd (f : Fin n → Fin m) (u x : Fin n) : rename f (ord u x) = ord (f u) (f x) := by
  rw [ord,Line.rename_comp,SetArithmetic.two_map]; rfl

theorem atAsk (f : Fin n → Fin m) (u : Fin n) (p : HF.Formula (n+1)) :
    rename f (ask u p) = ask (f u) (rename (Fin.cases 0 (Fin.succ ∘ f)) p) := rfl

theorem inputs_map (f : Fin n → Fin m) (u k l : Fin n) :
    (inputs u k l).map (rename f) = inputs (f u) (f k) (f l) := by
  simp only [inputs,List.map_cons,List.map_nil,cut,low,down,first,next,firstRow,nextRow,
    Line.rename_ex,Line.rename_and,atBig,atInner,atOrd,rename]
  rfl

theorem later_map (f : Fin n → Fin m) (u a : Fin n) :
    rename f (later u a) = later (f u) (f a) := by
  simp only [later,pick,atAsk,Line.rename_and,atOrd,atInner,rename]
  rfl

theorem conclusion_map (f : Fin n → Fin m) (u : Fin n) :
    rename f (conclusion u) = conclusion (f u) := by
  simp only [conclusion,choose,atAsk,Line.rename_and,atOrd,later_map,rename]
  rfl

theorem laterDepth (u a : Fin n) : depth (later u a) ≤ 512 := by
  have i := depthInner
  have o := depthOrd
  simp only [later,pick,ask,ord,inner,depth_and,depth_rename,depth]
  omega

theorem conclusionDepth (u : Fin n) : depth (conclusion u) ≤ 530 := by
  have i := laterDepth u.succ.succ 0
  have o := depthOrd
  simp only [conclusion,choose,ask,ord,depth_and,depth_rename,depth]
  omega

end Q5Bounds.Frontend.SetProof.Measure
end
