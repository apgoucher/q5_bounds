import Q5Bounds.Q5.Lower.Frontend.ForcingMeasureSlice

/-! # The trace test for an indexed intersection -/
noncomputable section

namespace Q5Bounds.Frontend.SetProof.Measure.Seed
open Q5Bounds.Q5.Lower
open LaverWA0 VonNeumannArithmetic
open Superhuge (subset both mapOn)
open SetArithmetic (rename)
open GraphKit (depth depth_ex depth_and depth_rename)
open CodeInduction
open private Line.rename_and Line.rename_ex from Q5Bounds.Q5.Lower.Frontend.CodeLineTheory

variable {n m : Nat} {Γ : List (HF.Formula n)}
  {M D J s l k δ g c i : Fin n}

def indexed (g δ : Fin n) : HF.Formula n :=
  .all (.all (.imp (entry g.succ.succ 1 0) (.mem 1 δ.succ.succ)))

def hasHit (g i J s : Fin n) :=
  ex (andF (entry g.succ i.succ 0) (hit J.succ s.succ 0))

def atEach (g δ J s : Fin n) : HF.Formula n :=
  .all (.imp (.mem 0 δ.succ) (hasHit g.succ 0 J.succ s.succ))

def inAll (x δ g : Fin n) : HF.Formula n :=
  .all (.imp (.mem 0 δ.succ)
    (.all (.imp (entry g.succ.succ 1 0) (.mem x.succ.succ 0))))

def sliced (c D δ g : Fin n) : HF.Formula n :=
  .all (both (.mem 0 c.succ) (andF (.mem 0 D.succ) (inAll 0 δ.succ g.succ)))

def traced (c D δ g J s : Fin n) :=
  andF (sliced c D δ g)
    (.imp (hit J s D) (.imp (atEach g δ J s) (hit J s c)))

def intersection (k M D J s : Fin n) : HF.Formula n :=
  .all (.imp (.mem 0 k.succ) (.all (.imp (mapOn 0 1 M.succ.succ)
    (andF (indexed 0 1) (ex (traced 0 D.succ.succ.succ 2 1
      J.succ.succ.succ s.succ.succ.succ))))))

def belowEach (c g : Fin n) : HF.Formula n :=
  .all (.all (.imp (entry g.succ.succ 1 0) (subset c.succ.succ 0)))

def lowerBound (M g : Fin n) := ex (andF (.mem 0 M.succ) (belowEach 0 g.succ))

theorem mapEach (f : Fin n → Fin m) (g δ J s : Fin n) :
    rename f (atEach g δ J s) = atEach (f g) (f δ) (f J) (f s) := by
  simp only [atEach,hasHit,Line.rename_ex,Line.rename_and,mapHit,rename]
  rfl

theorem entDepth (g i a : Fin n) :
    depth (entry g i a) = 24 := by
  change depth (rename (SetArithmetic.three g i a) (entry 0 1 2)) = _
  rw [depth_rename]
  decide +kernel

theorem graphDepth (g i a : Fin n) :
    depth (mapOn g i a) = 39 := by
  change depth (rename (SetArithmetic.three g i a) (mapOn 0 1 2)) = _
  rw [depth_rename]
  decide +kernel

theorem ordDepth (g i a : Fin n) :
    depth (ordered g i a) = 19 := by
  change depth (rename (SetArithmetic.three g i a) (ordered 0 1 2)) = _
  rw [depth_rename]
  decide +kernel

macro "intersection_bound" : tactic =>
  `(tactic| (simp only [price,R,intersection,lowerBound,belowEach,traced,sliced,inAll,
    indexed,atEach,hasHit,hit,both,subset,depth_and,depth_ex,depth_rename,depth,
    entDepth,graphDepth,ordDepth,functional] <;> decide +kernel))

theorem intersectionDepth (k M D J s : Fin n) : depth (intersection k M D J s) ≤ 512 := by
  intersection_bound

private theorem Has.chooseHit (h : Has Γ M D J s l)
    (v : Pr Γ (ex (andF (.mem 0 M.succ) (entry g.succ i.succ 0))) 64) :
    Pr Γ (hasHit g i J s) 160 := by
  let r := andF (.mem 0 M.succ) (entry g.succ i.succ 0)
  let Δ := r :: Γ.map (rename Fin.succ)
  have f : Pr Δ r 0 := take List.mem_cons_self
  unfold r at f
  have x := ((h.fresh.push r).read (f.left (by intersection_bound))).2
  have p := (f.right (by intersection_bound)).andI x (by intersection_bound)
  have out : Pr Δ (rename Fin.succ (hasHit g i J s)) 112 := by
    refine pad ?_ (show 111 ≤ 112 by decide)
    rw [hasHit,Line.rename_ex]
    refine Deriv.exI 0 (d:=99) ?_ ?_
    · simp only [Line.rename_and,mapHit]
      exact p
    · simp only [Line.rename_and,mapHit]
      intersection_bound
  exact v.exE out (by intersection_bound) (by intersection_bound)

/-- Project totality of the actual map and open a witness inside the
index binder. Only its entry and the seed hit pass through the binder. -/
theorem Has.hitEach (h : Has Γ M D J s l) (v : Pr Γ (mapOn g δ M) 0) :
    Pr Γ (atEach g δ J s) 166 := by
  have t : Pr Γ (.all (.imp (.mem 0 δ.succ)
      (ex (andF (.mem 0 M.succ.succ) (entry g.succ.succ 1 0))))) 48 := by
    have q := v.right (by intersection_bound)
    exact q.left (by intersection_bound)
  let Δ := HF.Formula.mem 0 δ.succ :: Γ.map (rename Fin.succ)
  have i : Pr Δ (.mem 0 δ.succ) 0 := take List.mem_cons_self
  have b := t.fresh.enlarge (show _ ≤ R by intersection_bound) le_rfl
  have u := ap (b.weaken (fun _ j => .tail _ j)) i
  have x := (h.fresh.push (.mem 0 δ.succ)).chooseHit (g:=g.succ) (i:=0)
    (pad u (by decide))
  exact x.impI.allI.enlarge (by intersection_bound) le_rfl

end Q5Bounds.Frontend.SetProof.Measure.Seed
end
