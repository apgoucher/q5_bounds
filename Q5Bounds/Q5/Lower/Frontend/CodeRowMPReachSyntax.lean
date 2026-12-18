import Q5Bounds.Q5.Lower.Frontend.CodeRowMPPaths
import Q5Bounds.Q5.Lower.Frontend.CodeDecoderReachOpen

/-! The literal reach matrix at distinct root and target slots. -/

noncomputable section
namespace Q5Bounds.Frontend.SetProof.Row.MP.Witness.Reach
open Q5Bounds.Q5.Lower
open LaverWA0 VonNeumannArithmetic
open CodeInduction
open Source.Forcing Source.Forcing.Arithmetic.Test
open SetArithmetic (rename two three)
open GraphKit (depth depth_and depth_rename depth_ex)
open Strong (Pf ap get extra pad carry raise room fit bind)
open private Line.rename_ex Line.rename_and Line.rename_comp Line.rename_number Line.rename_num
  from Q5Bounds.Q5.Lower.Frontend.CodeLineTheory
open DecoderArithmetic (Build done)

open Definable (pairAt reach)
variable {n m d e : Nat} {Γ : List (HF.Formula n)} {Δ : List (HF.Formula m)}
  {f : Fin n → Fin m} {p q : HF.Formula n} {a b i x y z t l r M v w : Fin n}

open private DecoderArithmetic.Path.boundMap DecoderArithmetic.Path.multipleMap from Q5Bounds.Q5.Lower.Frontend.CodeDecoderReachOpen

def bad (n : Nat) : HF.Formula n :=
  ex (ex (andF (empty 1) (andF (empty 0) (.mem 1 0))))

def same (a t : Fin n) := ex (andF (.eq 0 a.succ) (.eq 0 t.succ))

def different (a t : Fin n) := (same a t).imp (bad n)

def hop (a l M v : Fin n) := andF (number 0)
  (andF (link a.succ 0) (DecoderArithmetic.Path.point 0 l.succ M.succ v.succ))

def onward (a l M v : Fin n) := ex (hop a l M v)

def step (t l M v : Fin n) := HF.Formula.all <| .imp (number 0)
  (.imp (DecoderArithmetic.Path.point 0 l.succ M.succ v.succ)
    (.imp (different 0 t.succ) (onward 0 l.succ M.succ v.succ)))

def matrix (r t l M v : Fin n) :=
  andF (DecoderArithmetic.Path.multiple l M) (andF (DecoderArithmetic.Path.point r l M v) (andF (DecoderArithmetic.Path.point t l M v) (step t l M v)))

set_option maxHeartbeats 1000000 in
theorem exactReach (r t : Fin n) : pairAt reach r t =
    DecoderArithmetic.Path.guard (DecoderArithmetic.Path.guard (DecoderArithmetic.Path.guard (matrix r.succ.succ.succ t.succ.succ.succ 2 1 0))) := by
  unfold matrix step different bad
  rw [← numeralF,← numeralF]
  rfl

theorem prodMap (f : Fin n → Fin m) (q r M v : Fin n) :
    rename f (DecoderArithmetic.Path.product q r M v) = DecoderArithmetic.Path.product (f q) (f r) (f M) (f v) := by
  rw [DecoderArithmetic.Path.product,Children.renameFormula,Decoder.four_map,DecoderArithmetic.Path.product]

theorem pointMap (f : Fin n → Fin m) (r l M v : Fin n) :
    rename f (DecoderArithmetic.Path.point r l M v) = DecoderArithmetic.Path.point (f r) (f l) (f M) (f v) := by
  simp only [DecoderArithmetic.Path.point,Line.rename_and,DecoderArithmetic.Path.boundMap,DecoderArithmetic.Path.divides,Line.rename_ex,
    DecoderArithmetic.Path.factor,Line.rename_number,prodMap]
  rfl

theorem linkMap (f : Fin n → Fin m) (a t : Fin n) :
    rename f (link a t) = link (f a) (f t) := by rw [link,Children.renamePairAt,link]

theorem hopMap (f : Fin (n+1) → Fin m) (a l M v : Fin n) :
    rename f (hop a l M v) = andF (number (f 0))
      (andF (link (f a.succ) (f 0)) (DecoderArithmetic.Path.point (f 0) (f l.succ) (f M.succ) (f v.succ))) := by
  rw [hop,Line.rename_and,Line.rename_number,Line.rename_and,linkMap,pointMap]

theorem onwardMap (f : Fin n → Fin m) (a l M v : Fin n) :
    rename f (onward a l M v) = onward (f a) (f l) (f M) (f v) := by
  rw [onward,Line.rename_ex,hopMap]; rfl

theorem diffMap (f : Fin n → Fin m) (a t : Fin n) :
    rename f (different a t) = different (f a) (f t) := by
  simp only [different,same,bad,Line.rename_ex,Line.rename_and,empty,rename]
  rfl

theorem stepMap (f : Fin n → Fin m) (t l M v : Fin n) :
    rename f (step t l M v) = step (f t) (f l) (f M) (f v) := by
  simp only [step,rename,Line.rename_number,pointMap,diffMap,onwardMap]
  rfl

theorem matrixMap (f : Fin n → Fin m) (r t l M v : Fin n) :
    rename f (matrix r t l M v) = matrix (f r) (f t) (f l) (f M) (f v) := by
  simp only [matrix,Line.rename_and,DecoderArithmetic.Path.multipleMap,pointMap,stepMap]

theorem reachSize (r t : Fin n) : depth (pairAt reach r t) ≤ 2000 := by
  have h := depth_rename (two r t) (pairAt reach (0 : Fin 2) 1)
  rw [Children.renamePairAt] at h
  exact h.le.trans (by decide +kernel)

theorem matrixSize (r t l M v : Fin n) : depth (matrix r t l M v) ≤ 2000 := by
  have h := reachSize (0 : Fin 2) 1
  change depth (pairAt reach (0 : Fin 2) 1) ≤ 2000 at h
  rw [exactReach] at h
  simp only [DecoderArithmetic.Path.guard,depth_ex,depth_and] at h
  have h' : depth (matrix (3 : Fin 5) 4 2 1 0) ≤ 2000 := by
    change depth (matrix (0 : Fin 2).succ.succ.succ (1 : Fin 2).succ.succ.succ 2 1 0) ≤ 2000
    omega
  have e := depth_rename (Fin.cases v (Fin.cases M (Fin.cases l (two r t)))) (matrix 3 4 2 1 0)
  rw [matrixMap] at e
  exact e.le.trans h'

theorem sizes (a l M v : Fin n) : depth (DecoderArithmetic.Path.point a l M v) ≤ 2000 ∧
    depth (step a l M v) ≤ 2000 := by
  have h := matrixSize a a l M v
  simp only [matrix,depth_and] at h
  constructor <;> omega

theorem hopSize (a l M v : Fin n) : depth (hop a l M v) ≤ 2100 := by
  have h := (sizes 0 l.succ M.succ v.succ).1
  have s := linkSmall a.succ 0
  have q := DecoderLookup.numberDepth (0 : Fin (n+1))
  rw [hop,depth_and,depth_and]
  omega

theorem onwardSize (a l M v : Fin n) : depth (onward a l M v) ≤ 2200 := by
  have h := hopSize a l M v
  rw [onward,depth_ex]
  omega

end Q5Bounds.Frontend.SetProof.Row.MP.Witness.Reach
