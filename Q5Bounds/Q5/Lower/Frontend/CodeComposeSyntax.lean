import Q5Bounds.Q5.Lower.Frontend.CodeComposeLogic

/-! # Substitution for levels, restrictions, and fixed-history induction -/
noncomputable section
namespace Q5Bounds.Frontend.SetProof.Order.Compose
open Q5Bounds.Q5.Lower
open LaverWA0 VonNeumannArithmetic
open CodeInduction CodeInduction.ForcedFinish
open GraphKit (depth depth_rename depth_and depth_ex)
open GraphKit.Orders (relationF dep_relation)
open Force (Pf K get ap pad)
open SetArithmetic (rename two three)
open private Line.rename_and Line.rename_ex Line.rename_comp from Q5Bounds.Q5.Lower.Frontend.CodeLineTheory

variable {n m d e : Nat} {Γ : List (HF.Formula n)} {Ω : List (HF.Formula 1)}
  {x y z u v w : Fin n} {p q : HF.Formula n}

open Q5Bounds.Choice.SetForcing
open Q5Bounds.Choice.SetForcing.Certificate (tripleF)
open Q5Bounds.Choice.SetForcing.Term (consistentF)
open GraphKit.Orders (stepF regularF coordinateF inLevelF cutF rawF dep_step
  dep_coord dep_cut dep_raw dep_in dep_triple dep_con)
open Q5Bounds.Theory (ordinalFormula transitiveFormula)
open Line.Ground (beforeF progressiveF inductionF depth_induction)
open Foundation (close reopenAt)
variable {g s t r a b c : Fin n} {Δ : List (HF.Formula m)} {σ : Fin n → Fin m}

open private Order.cut Order.level Order.coord from Q5Bounds.Q5.Lower.Frontend.CodeSetOrderSyntax

def test (g x t r : Fin n) :=
  ex (andF (cutF x.succ t.succ 0) (tripleF g.succ t.succ r.succ 0))

def raw (x : Fin n) := rename (fun _ => x) rawF

def prior (s g : Fin n) :=
  HF.Formula.all (.imp (.mem 0 s.succ) (atStage 0 g.succ))

def equation (g t x y : Fin n) := iffF (tripleF g t x y) (stepF g t x y)

def rows (g t : Fin n) :=
  HF.Formula.all (.all (equation g.succ.succ t.succ.succ 1 0))

theorem renLevel (σ : Fin n → Fin m) (s u : Fin n) :
    rename σ (level s u) = level (σ s) (σ u) := by
  rw [level,Line.rename_comp,SetArithmetic.two_map]
  rfl

theorem renIn (σ : Fin n → Fin m) (x s : Fin n) :
    rename σ (inLevelF x s) = inLevelF (σ x) (σ s) := Order.level ..

theorem renCoord (σ : Fin n → Fin m) (t : Fin n) :
    rename σ (coordinateF t) = coordinateF (σ t) := Order.coord ..

theorem renReg (σ : Fin n → Fin m) (t : Fin n) :
    rename σ (regularF t) = regularF (σ t) := by
  rw [regularF,Line.rename_comp]
  rfl

theorem renCut (σ : Fin n → Fin m) (x s t : Fin n) :
    rename σ (cutF x s t) = cutF (σ x) (σ s) (σ t) := Order.cut ..

theorem renRaw (σ : Fin n → Fin m) (x : Fin n) :
    rename σ (raw x) = raw (σ x) := by
  rw [raw,Line.rename_comp]
  rfl

theorem renTriple (σ : Fin n → Fin m) (g t x y : Fin n) :
    rename σ (tripleF g t x y) = tripleF (σ g) (σ t) (σ x) (σ y) := rfl

theorem renTest (σ : Fin n → Fin m) (g x t r : Fin n) :
    rename σ (test g x t r) = test (σ g) (σ x) (σ t) (σ r) := by
  rw [test,Line.rename_ex,Line.rename_and,renCut,renTriple]
  rfl

theorem renCons (σ : Fin n → Fin m) (g x y t r : Fin n) :
    rename σ (consistentF g x y t r) = consistentF (σ g) (σ x) (σ y) (σ t) (σ r) := rfl

theorem renEquation (σ : Fin n → Fin m) (g t x y : Fin n) :
    rename σ (equation g t x y) = equation (σ g) (σ t) (σ x) (σ y) := by
  simp only [equation,iffF,Line.rename_and,rename,renTriple,renameStep]

theorem renRows (σ : Fin n → Fin m) (g t : Fin n) :
    rename σ (rows g t) = rows (σ g) (σ t) := by
  simp only [rows,rename,renEquation]
  rfl

theorem renChain (σ : Fin n → Fin m) (g s x y z : Fin n) :
    rename σ (chain g s x y z) = chain (σ g) (σ s) (σ x) (σ y) (σ z) := by
  simp only [chain,rename,renameStep]

theorem renStage (σ : Fin n → Fin m) (s g : Fin n) :
    rename σ (atStage s g) = atStage (σ s) (σ g) := by
  simp only [atStage,allChains,rename,renReg,renameHistory,renChain]
  rfl

theorem renPrior (σ : Fin n → Fin m) (s g : Fin n) :
    rename σ (prior s g) = prior (σ s) (σ g) := by
  simp only [prior,rename,renStage]
  rfl

theorem renBounded (σ : Fin n → Fin m) (x s : Fin n) :
    rename σ (bounded x s) = bounded (σ x) (σ s) := by
  simp only [bounded,rename,renIn]
  rfl

theorem renLower (σ : Fin n → Fin m) (x s : Fin n) :
    rename σ (lowerBound x s) = lowerBound (σ x) (σ s) := by
  simp only [lowerBound,Line.rename_ex,Line.rename_and,rename,renBounded]
  rfl

theorem renLaw (σ : Fin n → Fin m) (s u : Fin n) :
    rename σ (levelLaw s u) = levelLaw (σ s) (σ u) := by
  simp only [levelLaw,iffF,Line.rename_and,rename,renLower]
  rfl

theorem renLevelAt (σ : Fin n → Fin m) (s : Fin n) :
    rename σ (levelAt s) = levelAt (σ s) := by
  simp only [levelAt,rename,renLevel,renLaw]
  rfl

theorem depthTest (g x t r : Fin n) : depth (test g x t r) ≤ 80 := by
  have a := dep_cut x.succ t.succ 0
  have b := dep_triple g.succ t.succ r.succ 0
  simp only [test,depth_ex,depth_and]
  omega

theorem depthRaw (x : Fin n) : depth (raw x) ≤ 300 :=
  (depth_rename _ _).le.trans dep_raw

theorem depthPrior (s g : Fin n) : depth (prior s g) ≤ 354 := by
  have a := stageDepth 0 g.succ
  simp only [prior,depth]
  omega

end Q5Bounds.Frontend.SetProof.Order.Compose
end
