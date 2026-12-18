import Q5Bounds.Q5.Lower.Frontend.CodeDecoderCommutativeRow

/-! # One Separation predicate for monotonicity of sums and products

The index i occupies slot 0 and the fixed parameter x occupies slot 1.
Open j,u,v to compare two outputs at j ≤ i. Each arithmetic graph
itself guards its three slots.
-/
noncomputable section
namespace Q5Bounds.Frontend.SetProof.DecoderArithmetic.Monotone
open Q5Bounds.Q5.Lower
open LaverWA0 VonNeumannArithmetic
open CodeInduction
open Source.Forcing.Arithmetic (prodF)
open SetArithmetic (rename two three)
open GraphKit (depth depth_and depth_rename depth_ex)
open private Line.rename_ex Line.rename_and Line.rename_number Line.rename_plus
  Line.rename_prod Line.rename_pair Line.rename_comp
  from Q5Bounds.Q5.Lower.Frontend.CodeLineTheory
open AddSeed
open Values (Data carry closedMap bind room fit num succMap rel relMap renRel)
open Unpair (before plusMap prodMap splitAt left right)
open Commutative (Facts)
variable {n m d e : Nat} {Γ : List (HF.Formula n)} {p q : HF.Formula n}
    {Δ : List (HF.Formula m)} {f : Fin n → Fin m}
    {x y z w a b i j t u v k : Fin n} {R : HF.Formula 3}

def rule (R : HF.Formula 3) (x i j u v : Fin n) :=
  (rel R x j u).imp ((rel R x i v).imp (before u v))

def both (x i j u v : Fin n) :=
  andF (rule symbols.add x i j u v) (rule symbols.mul x i j u v)

def check (x i j u v : Fin n) := (before j i).imp (both x i j u v)

def last (x i j u : Fin n) :=
  HF.Formula.all (check x.succ i.succ j.succ u.succ 0)

def outputs (x i j : Fin n) :=
  HF.Formula.all (last x.succ i.succ j.succ 0)

def rows (x i : Fin n) := HF.Formula.all (outputs x.succ i.succ 0)

def point (x i : Fin n) := andF (number i) (rows x i)

def separation := Values.sep (point 1 0)
abbrev Ind (Γ : List (HF.Formula n)) := Order.closed n separation ∈ Γ

theorem ruleMap (f : Fin n → Fin m) (R : HF.Formula 3) (x i j u v : Fin n) :
    rename f (rule R x i j u v) = rule R (f x) (f i) (f j) (f u) (f v) := by
  rw [rule,rename,renRel,rename,renRel]
  rfl

theorem bothMap (f : Fin n → Fin m) (x i j u v : Fin n) :
    rename f (both x i j u v) = both (f x) (f i) (f j) (f u) (f v) := by
  rw [both,Line.rename_and,ruleMap,ruleMap,both]

theorem checkMap (f : Fin n → Fin m) (x i j u v : Fin n) :
    rename f (check x i j u v) = check (f x) (f i) (f j) (f u) (f v) := by
  rw [check,rename,bothMap]
  rfl

theorem lastMap (f : Fin n → Fin m) (x i j u : Fin n) :
    rename f (last x i j u) = last (f x) (f i) (f j) (f u) := by
  rw [last,rename,checkMap]
  rfl

theorem outputsMap (f : Fin n → Fin m) (x i j : Fin n) :
    rename f (outputs x i j) = outputs (f x) (f i) (f j) := by
  rw [outputs,rename,lastMap]
  rfl

theorem rowsMap (f : Fin n → Fin m) (x i : Fin n) :
    rename f (rows x i) = rows (f x) (f i) := by
  rw [rows,rename,outputsMap]
  rfl

theorem pointMap (f : Fin n → Fin m) (x i : Fin n) :
    rename f (point x i) = point (f x) (f i) := by
  rw [point,Line.rename_and,Line.rename_number,rowsMap,point]

theorem testAt (x i : Fin n) : Values.test (point 1 0) x i = point x i := by
  rw [Values.test,pointMap]; rfl

theorem ruleDepth (R : HF.Formula 3) (x i j u v : Fin n) :
    depth (rule R x i j u v) = max (depth R) 2 + 2 := by
  have h : depth (before u v) = 2 := rfl
  simp only [rule,depth,rel,depth_rename,h]
  omega

theorem bothDepth (x i j u v : Fin n) : depth (both x i j u v) = 134 := by
  rw [both,depth_and,ruleDepth,ruleDepth]
  decide +kernel

theorem checkDepth (x i j u v : Fin n) : depth (check x i j u v) = 135 := by
  rw [check,depth,bothDepth,show depth (before j i) = 2 from rfl]
  rfl

theorem lastDepth (x i j u : Fin n) : depth (last x i j u) = 136 := by
  rw [last,depth,checkDepth]

theorem outputsDepth (x i j : Fin n) : depth (outputs x i j) = 137 := by
  rw [outputs,depth,lastDepth]

theorem rowsDepth (x i : Fin n) : depth (rows x i) = 138 := by
  rw [rows,depth,outputsDepth]

theorem pointDepth (x i : Fin n) : depth (point x i) = 141 := by
  rw [point,depth_and,AddAdvance.numDepth,rowsDepth]
  rfl

theorem small : depth (Values.test (point 1 0) (1 : Fin 5) 0) ≤ 210 := by
  rw [testAt,pointDepth]; decide

end Q5Bounds.Frontend.SetProof.DecoderArithmetic.Monotone
end
