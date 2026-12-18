import Q5Bounds.Q5.Lower.Frontend.ForcingMeasureSlice

/-! # Regressing a graph at the seed

The trace J is used on graphs from subsets of D to l, as well as on
subsets and points. Coverage gives an index below l for a value in s.
The transfer test is the instance of Transfer.regressive evaluated at s.
-/
noncomputable section
namespace Q5Bounds.Frontend.SetProof.Measure.Seed
open Q5Bounds.Q5.Lower
open LaverWA0 VonNeumannArithmetic
open Superhuge (subset mapOn)
open SetArithmetic (rename)
open GraphKit (depth depth_ex depth_and depth_rename)
open CodeInduction
open private Line.rename_and Line.rename_ex from Q5Bounds.Q5.Lower.Frontend.CodeLineTheory

variable {n m : Nat} {Γ : List (HF.Formula n)} {D J s l a g i t : Fin n}

def descends (g : Fin n) : HF.Formula n :=
  .all (.all (.imp (entry g.succ.succ 1 0) (.mem 0 1)))

def regressiveAt (a g : Fin n) : HF.Formula n :=
  .all (.imp (.mem 0 a.succ) (ex (andF (.mem 0 1) (entry g.succ.succ 1 0))))

def covers (J s l : Fin n) : HF.Formula n :=
  .all (.imp (.mem 0 s.succ)
    (ex (andF (.mem 0 l.succ.succ) (entry J.succ.succ 0 1))))

def traceEntry (J s g t : Fin n) : HF.Formula n :=
  ex (andF (entry J.succ g.succ 0) (entry 0 s.succ t.succ))

def traceIndex (J s g i : Fin n) : HF.Formula n :=
  ex (andF (entry J.succ i.succ 0) (traceEntry J.succ s.succ g.succ 0))

def seedValue (J s g : Fin n) : HF.Formula n :=
  ex (andF (.mem 0 s.succ) (traceEntry J.succ s.succ g.succ 0))

def transferRegression (D J s l : Fin n) : HF.Formula n :=
  .all (.all (.imp (subset 1 D.succ.succ) (.imp (mapOn 0 1 l.succ.succ)
    (.imp (regressiveAt 1 0) (.imp (hit J.succ.succ s.succ.succ 1)
      (seedValue J.succ.succ s.succ.succ 0))))))

def regression (D J s l : Fin n) : HF.Formula n :=
  andF (covers J s l) (transferRegression D J s l)

def seedIndex (J s g l : Fin n) : HF.Formula n :=
  ex (andF (.mem 0 l.succ) (traceIndex J.succ s.succ g.succ 0))

theorem regOrderedDepth (x y z : Fin n) : depth (ordered x y z) = 19 := by
  change depth (rename (SetArithmetic.three x y z) (ordered 0 1 2)) = 19
  rw [depth_rename]
  decide +kernel

macro "regress_bound" : tactic =>
  `(tactic| (simp only [price,R,regression,transferRegression,regressiveAt,seedIndex,
     traceIndex,seedValue,covers,traceEntry,descends,mapOn,functional,entry,
     hit,subset,regOrderedDepth,depth_rename,depth_ex,depth_and,depth] <;> decide +kernel))

theorem regressionDepth (D J s l : Fin n) : depth (regression D J s l) ≤ 512 := by
  regress_bound

theorem mapOnRename (f : Fin n → Fin m) (g a l : Fin n) :
    rename f (mapOn g a l) = mapOn (f g) (f a) (f l) := rfl

theorem mapTraceIndex (f : Fin n → Fin m) (J s g i : Fin n) :
    rename f (traceIndex J s g i) = traceIndex (f J) (f s) (f g) (f i) := rfl

private theorem mapRegressive (f : Fin n → Fin m) (a g : Fin n) :
    rename f (regressiveAt a g) = regressiveAt (f a) (f g) := rfl

private theorem mapSeedValue (f : Fin n → Fin m) (J s g : Fin n) :
    rename f (seedValue J s g) = seedValue (f J) (f s) (f g) := rfl

theorem mapRegression (f : Fin n → Fin m) (D J s l : Fin n) :
    rename f (regression D J s l) = regression (f D) (f J) (f s) (f l) := by
  simp only [regression,transferRegression,Line.rename_and,rename,mapSub,mapOnRename,
    mapRegressive,mapHit,mapSeedValue]
  rfl

/-- Totality produces a graph value. Pointwise descent puts that same value
inside the argument, as required by the transfer test. -/
theorem regressiveOf (m : Pr Γ (mapOn g a l) 0) (r : Pr Γ (descends g) 0) :
    Pr Γ (regressiveAt a g) 128 := by
  let Δ := HF.Formula.mem 0 a.succ :: Γ.map (rename Fin.succ)
  let u := andF (.mem 0 l.succ.succ) (entry g.succ.succ 1 0)
  let Θ := u :: Δ.map (rename Fin.succ)
  have y := (m.right (by regress_bound)).left (by regress_bound)
  have x : Pr Δ (.mem 0 a.succ) 0 := take List.mem_cons_self
  have z : Pr Δ (.imp (.mem 0 a.succ) (ex u)) 50 :=
    (y.fresh.weaken (fun _ h => .tail _ h)).enlarge (by regress_bound) le_rfl
  have e : Pr Θ (entry g.succ.succ 1 0) 24 :=
    (take (Γ:=Θ) (p:=u) (d:=0) List.mem_cons_self).right (by regress_bound)
  have f : Pr Θ (.imp (entry g.succ.succ 1 0) (.mem 0 1)) 4 :=
    ((r.fresh.weaken (Θ:=Δ) (fun _ h => .tail _ h)).fresh.weaken
      (fun _ h => .tail _ h)).enlarge (by regress_bound) le_rfl
  have pair := (ap f e).andI e (by regress_bound)
  have w : Pr Δ (ex (andF (.mem 0 1) (entry g.succ.succ 1 0))) 109 :=
    (ap z x).exE (pair.exFresh (by regress_bound)) (by unfold u; regress_bound) (by regress_bound)
  exact w.impI.allI.enlarge (by regress_bound) (by decide)

private theorem readIndex (v : Pr Γ (seedValue J s g) 132) (c : Pr Γ (covers J s l) 24) :
    Pr Γ (seedIndex J s g l) 320 := by
  let w := andF (.mem 0 s.succ) (traceEntry J.succ s.succ g.succ 0)
  let Δ := w :: Γ.map (rename Fin.succ)
  have q : Pr Δ w 0 := take List.mem_cons_self
  have f : Pr Δ (.imp (.mem 0 s.succ)
      (ex (andF (.mem 0 l.succ.succ) (entry J.succ.succ 0 1)))) 26 :=
    (c.fresh.weaken (fun _ h => .tail _ h)).enlarge (by regress_bound) le_rfl
  have b := ap f (q.left (by regress_bound))
  let u := andF (.mem 0 l.succ.succ) (entry J.succ.succ 0 1)
  let Θ := u :: Δ.map (rename Fin.succ)
  have p : Pr Θ u 0 := take List.mem_cons_self
  have inc : Force.extend Fin.succ Δ Θ := fun _ h => .tail _ (List.mem_map_of_mem h)
  have h : Pr Θ (traceEntry J.succ.succ s.succ.succ g.succ.succ 1) 24 :=
    move inc (q.right (by regress_bound))
  have pair := (p.right (by regress_bound)).andI h (by regress_bound)
  have y : Pr Θ (traceIndex J.succ.succ s.succ.succ g.succ.succ 0) 60 :=
    Deriv.exI 1 pair (by regress_bound)
  have out := (p.left (by regress_bound)).andI y (by regress_bound)
  have r : Pr Δ (seedIndex J.succ s.succ g.succ l.succ) 144 :=
    b.exE (out.exFresh (by regress_bound)) (by regress_bound) (by regress_bound)
  exact pad (v.exE (q:=seedIndex J s g l) r (by regress_bound) (by regress_bound)) (by decide)

theorem regressionAt (v : Pr Γ (regression D J s l) 0)
    (ad : Pr Γ (subset a D) 51) (m : Pr Γ (mapOn g a l) 0)
    (r : Pr Γ (descends g) 0) (ha : Pr Γ (hit J s a) 51) :
    Pr Γ (seedIndex J s g l) 320 := by
  have i := specialize (v.right (by regress_bound)) a (by regress_bound)
  simp only [rename,mapSub,mapOnRename,mapRegressive,mapHit,mapSeedValue] at i
  have j := specialize i g (by regress_bound)
  simp only [rename,mapSub,mapOnRename,mapRegressive,mapHit,mapSeedValue] at j
  have f := ap (ap (ap (ap j ad) m) (regressiveOf m r)) ha
  exact readIndex (pad f (by decide)) (v.left (by regress_bound))

end Q5Bounds.Frontend.SetProof.Measure.Seed
end
