import Q5Bounds.Q5.Lower.Frontend.CodeOrderInduction
import Q5Bounds.Q5.Lower.Frontend.CodeFoundationOrdinary

/-! # Ground inputs for fixed-history composition -/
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

def iffF (p q : HF.Formula n) := andF (p.imp q) (q.imp p)

def meet (x y z : Fin n) :=
  HF.Formula.all (iffF (.mem 0 z.succ) (andF (.mem 0 x.succ) (.mem 0 y.succ)))

def intersection : HF.Formula 0 := .all (.all (ex (meet 2 1 0)))

def level (s U : Fin n) := rename (two U s) GraphKit.levelFormula

def sub (p U : Fin n) : HF.Formula n :=
  .all (.imp (.mem 0 p.succ) (.mem 0 U.succ))

def bounded (p t : Fin n) : HF.Formula n :=
  .all (.imp (.mem 0 p.succ) (inLevelF 0 t.succ))

def lowerBound (p s : Fin n) :=
  ex (andF (.mem 0 s.succ) (bounded p.succ 0))

def levelLaw (s U : Fin n) :=
  andF (sub s U) (.all (iffF (.mem 0 U.succ) (lowerBound 0 s.succ)))

def levelAt (s : Fin n) :=
  (ordinalFormula s).imp (.all ((level s.succ 0).imp (levelLaw s.succ 0)))

def Q : HF.Formula 1 := levelAt 0

def chain (g s x y z : Fin n) :=
  (stepF g s x y).imp ((stepF g s y y).imp ((stepF g s y z).imp (stepF g s x z)))

def allChains (g s : Fin n) : HF.Formula n :=
  .all (.all (.all (chain g.succ.succ.succ s.succ.succ.succ 2 1 0)))

def atStage (s g : Fin n) :=
  (regularF s).imp ((history g s).imp (allChains g s))

def C : HF.Formula 2 := atStage 0 1

theorem intersectionDepth : depth intersection = 13 := by decide

theorem boundedDepth (x t : Fin n) : depth (bounded x t) ≤ 62 := by
  have h := dep_in 0 t.succ
  simp only [bounded,depth]
  omega

theorem lowerDepth (x t : Fin n) : depth (lowerBound x t) ≤ 68 := by
  have h := boundedDepth x.succ 0
  simp only [lowerBound,depth_ex,depth_and,depth]
  omega

theorem levelDepth (s U : Fin n) : depth (level s U) ≤ 47 := by
  rw [level,depth_rename]
  decide

theorem levelLawDepth (s U : Fin n) : depth (levelLaw s U) ≤ 76 := by
  have h := lowerDepth 0 s.succ
  simp only [levelLaw,sub,iffF,depth_and,depth]
  omega

theorem levelAtDepth (s : Fin n) : depth (levelAt s) ≤ 80 := by
  have h := levelLawDepth s.succ 0
  have k := levelDepth s.succ 0
  have j : depth (ordinalFormula s) ≤ 40 := of_decide_eq_true rfl
  simp only [levelAt,depth]
  omega

theorem Qdepth : depth Q ≤ 80 := levelAtDepth 0

theorem regDepth (s : Fin n) : depth (regularF s) ≤ 200 := by
  rw [regularF,depth_rename]
  exact regularDepth

open private Change.historyDepth from Q5Bounds.Q5.Lower.Frontend.CodeOrderInduction

theorem histDepth (g s : Fin n) : depth (history g s) ≤ 350 := Change.historyDepth ..

theorem chainDepth (g s x y z : Fin n) : depth (chain g s x y z) ≤ 343 := by
  have a := dep_step g s x y
  have b := dep_step g s y y
  have c := dep_step g s y z
  have f := dep_step g s x z
  simp only [chain,depth]
  omega

theorem stageDepth (s g : Fin n) : depth (atStage s g) ≤ 352 := by
  have h := histDepth g s
  have r := regDepth s
  have k := chainDepth g.succ.succ.succ s.succ.succ.succ 2 1 0
  simp only [atStage,allChains,depth]
  omega

theorem Cdepth : depth C ≤ 352 := stageDepth 0 1

structure Inputs (Ω : List (HF.Formula 1)) : Prop where
  equality : Equality Ω
  meet : closedAtInput intersection ∈ Ω
  levels : closedAtInput (close (inductionF Q)) ∈ Ω
  steps : closedAtInput (close (inductionF C)) ∈ Ω

def augment (Ω : List (HF.Formula 1)) :=
  closedAtInput (close (inductionF C)) :: closedAtInput (close (inductionF Q)) :: Ω

theorem augmentBackground (b : Background Ω) : Background (augment Ω) :=
  (b.consClosed (Foundation.ordinary Q (by decide) (Qdepth.trans (by decide)))
    le_rfl le_rfl).consClosed (Foundation.ordinary C (by decide) (Cdepth.trans (by decide)))
      le_rfl le_rfl

end Q5Bounds.Frontend.SetProof.Order.Compose
end
