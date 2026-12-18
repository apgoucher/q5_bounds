import Q5Bounds.Q5.Lower.Frontend.ForcingMeasureRegress

/-! # Normality from a seed trace and graph fibers

For a large a and descending g, apply regression at s. Select the
fiber on a of the resulting index i. The transferred defining equation
puts s in the image of this fiber, so the measure test accepts it.
-/
noncomputable section
namespace Q5Bounds.Frontend.SetProof.Measure.Seed
open Q5Bounds.Q5.Lower
open LaverWA0 VonNeumannArithmetic
open Superhuge (subset both mapOn)
open SetArithmetic (rename)
open GraphKit (depth depth_ex depth_and depth_rename)
open CodeInduction
open private Line.rename_and Line.rename_ex from Q5Bounds.Q5.Lower.Frontend.CodeLineTheory

variable {n m : Nat} {Γ : List (HF.Formula n)} {M D J s l a g i b : Fin n}

def fiberEquation (b a g i : Fin n) : HF.Formula n :=
  .all (both (.mem 0 b.succ) (andF (.mem 0 a.succ) (entry g.succ 0 i.succ)))

def fiberReceipt (J s a g i b : Fin n) : HF.Formula n :=
  andF (fiberEquation b a g i)
    (.imp (hit J s a) (.imp (traceIndex J s g i) (hit J s b)))

def fiber (D J s l : Fin n) : HF.Formula n :=
  .all (.all (.all (.imp (subset 2 D.succ.succ.succ)
    (.imp (mapOn 1 2 l.succ.succ.succ) (.imp (.mem 0 l.succ.succ.succ)
      (ex (fiberReceipt J.succ.succ.succ.succ s.succ.succ.succ.succ 3 2 1 0)))))))

def constantOn (b g i : Fin n) : HF.Formula n :=
  .all (.imp (.mem 0 b.succ) (entry g.succ 0 i.succ))

def hasFiber (M l a g i : Fin n) : HF.Formula n :=
  ex (andF (.mem i.succ l.succ) (andF (.mem 0 M.succ)
    (andF (subset 0 a.succ) (constantOn 0 g.succ i.succ))))

def hasIndex (M l a g : Fin n) : HF.Formula n :=
  ex (hasFiber M.succ l.succ a.succ g.succ 0)

macro "fiber_bound" : tactic =>
  `(tactic| (simp only [price,R,fiber,fiberReceipt,fiberEquation,constantOn,hasFiber,
     hasIndex,seedIndex,traceIndex,traceEntry,descends,mapOn,functional,entry,both,
     hit,subset,regOrderedDepth,depth_rename,depth_ex,depth_and,depth] <;> decide +kernel))

theorem fiberDepth (D J s l : Fin n) : depth (fiber D J s l) ≤ 512 := by
  fiber_bound

private theorem mapFiberReceipt (f : Fin n → Fin m) (J s a g i b : Fin n) :
    rename f (fiberReceipt J s a g i b) =
      fiberReceipt (f J) (f s) (f a) (f g) (f i) (f b) := by
  simp only [fiberReceipt,Line.rename_and,rename,mapHit,mapTraceIndex]
  rfl

theorem mapFiber (f : Fin n → Fin m) (D J s l : Fin n) :
    rename f (fiber D J s l) = fiber (f D) (f J) (f s) (f l) := by
  simp only [fiber,Line.rename_ex,rename,mapSub,mapOnRename,mapFiberReceipt]
  rfl

private theorem fiberAt (v : Pr Γ (fiber D J s l) 0) (ad : Pr Γ (subset a D) 51)
    (m : Pr Γ (mapOn g a l) 0) (z : Pr Γ (.mem i l) 24) :
    Pr Γ (ex (fiberReceipt J.succ s.succ a.succ g.succ i.succ 0)) 54 := by
  have x := specialize v a (by fiber_bound)
  simp only [rename,Line.rename_ex,mapSub,mapOnRename,mapFiberReceipt] at x
  have y := specialize x g (by fiber_bound)
  simp only [rename,Line.rename_ex,mapSub,mapOnRename,mapFiberReceipt] at y
  have w := specialize y i (by fiber_bound)
  simp only [rename,Line.rename_ex,mapSub,mapOnRename,mapFiberReceipt] at w
  exact ap (ap (ap w ad) m) z

private theorem fiberParts (v : Pr Γ (fiberEquation b a g i) 24) :
    Pr Γ (subset b a) 96 ∧ Pr Γ (constantOn b g i) 96 := by
  let Δ := HF.Formula.mem 0 b.succ :: Γ.map (rename Fin.succ)
  have t : Pr (Γ.map (rename Fin.succ))
      (both (.mem 0 b.succ) (andF (.mem 0 a.succ) (entry g.succ 0 i.succ))) 26 :=
    v.fresh.enlarge (by fiber_bound) le_rfl
  have x : Pr Δ (.mem 0 b.succ) 0 := take List.mem_cons_self
  have u := ap ((t.left (by fiber_bound)).weaken (fun _ h => .tail _ h)) x
  have y := u.left (by fiber_bound)
  have z := u.right (by fiber_bound)
  exact ⟨y.impI.allI.enlarge (by fiber_bound) (by decide),
    z.impI.allI.enlarge (by fiber_bound) (by decide)⟩

private theorem Has.selectFiber (h : Has Γ M D J s l) (v : Pr Γ (fiber D J s l) 0)
    (ad : Pr Γ (subset a D) 51) (m : Pr Γ (mapOn g a l) 0) (ha : Pr Γ (hit J s a) 51)
    (w : Pr Γ (andF (.mem i l) (traceIndex J s g i)) 0) :
    Pr Γ (hasFiber M l a g i) 320 := by
  have z := w.left (by fiber_bound)
  have u := fiberAt v ad m z
  let q := fiberReceipt J.succ s.succ a.succ g.succ i.succ 0
  let Δ := q :: Γ.map (rename Fin.succ)
  have e : Force.extend Fin.succ Γ Δ := fun _ t => .tail _ (List.mem_map_of_mem t)
  have r : Pr Δ q 0 := take List.mem_cons_self
  obtain ⟨ba,constant⟩ := fiberParts (r.left (by fiber_bound))
  have p := move e ha
  have x := move e (w.right (by fiber_bound))
  rw [mapHit] at p
  rw [mapTraceIndex] at x
  have hb := ap (ap (r.right (by fiber_bound)) p) x
  have bm := (h.map e).write (subTrans ba (move e ad)) hb
  have out := (move e z).andI
    (bm.andI (ba.andI constant (by fiber_bound)) (by fiber_bound)) (by fiber_bound)
  exact pad (u.exE (q:=hasFiber M l a g i)
    (out.exFresh (by fiber_bound)) (by fiber_bound) (by fiber_bound)) (by decide)

private theorem Has.selectIndex (h : Has Γ M D J s l) (r : Pr Γ (regression D J s l) 0)
    (f : Pr Γ (fiber D J s l) 0) (am : Pr Γ (.mem a M) 0)
    (m : Pr Γ (mapOn g a l) 0) (d : Pr Γ (descends g) 0) :
    Pr Γ (hasIndex M l a g) 384 := by
  obtain ⟨ad,ha⟩ := h.read am
  have x := regressionAt r ad m d ha
  let q := andF (.mem 0 l.succ) (traceIndex J.succ s.succ g.succ 0)
  let Δ := q :: Γ.map (rename Fin.succ)
  have e : Force.extend Fin.succ Γ Δ := fun _ t => .tail _ (List.mem_map_of_mem t)
  have u := move e ha
  have v := move e f
  have z := move e m
  rw [mapHit] at u
  rw [mapFiber] at v
  rw [mapOnRename] at z
  have out := (h.map e).selectFiber (i:=0) (a:=a.succ) v (move e ad) z u (take List.mem_cons_self)
  exact pad (x.exE (q:=hasIndex M l a g)
    (out.exFresh (by fiber_bound)) (by fiber_bound) (by fiber_bound)) (by decide)

/-- Normality at the same M and l used for the ultrafilter and fineness. -/
theorem Has.normal (h : Has Γ M D J s l) (r : Pr Γ (regression D J s l) 0)
    (f : Pr Γ (fiber D J s l) 0) : Pr Γ (Superhuge.normal M l) 1024 := by
  let Δ := HF.Formula.mem 0 M.succ :: Γ.map (rename Fin.succ)
  let Θ := descends 0 :: mapOn 0 1 l.succ.succ :: Δ.map (rename Fin.succ)
  have i : Force.extend Fin.succ Γ Δ := fun _ t => .tail _ (List.mem_map_of_mem t)
  have j : Force.extend Fin.succ Δ Θ :=
    fun _ t => .tail _ (.tail _ (List.mem_map_of_mem t))
  have a : Pr Θ (.mem 1 M.succ.succ) 0 := take (.tail _ (.tail _ List.mem_cons_self))
  have m : Pr Θ (mapOn 0 1 l.succ.succ) 0 := take (.tail _ List.mem_cons_self)
  have d : Pr Θ (descends 0) 0 := take List.mem_cons_self
  have x := move j (move i r)
  have y := move j (move i f)
  rw [mapRegression,mapRegression] at x
  rw [mapFiber,mapFiber] at y
  have u := ((h.map i).map j).selectIndex x y a m d
  exact u.impI.impI.allI.impI.allI.enlarge (by fiber_bound) (by decide)

end Q5Bounds.Frontend.SetProof.Measure.Seed
end
