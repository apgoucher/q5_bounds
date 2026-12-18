import Q5Bounds.Q5.Lower.Frontend.CodeSiteMeasureCompareFirst
noncomputable section
namespace Q5Bounds.Frontend.SetProof.Measure.Seed.Support.Pick.Comparison
open Q5Bounds.Q5.Lower
open LaverWA0 VonNeumannArithmetic
open Q5Bounds.Theory (ordinalFormula transitiveFormula)
open CodeInduction
open Line.Ground (inductionF beforeF progressiveF)
open Superhuge (subset both uncountableCardinal)
open Q5Bounds.Frontend.SetProof.Order (closed EqEnv)
open SetArithmetic (rename two)
open private Line.downF from Q5Bounds.Q5.Lower.Frontend.CodeRegion

variable {n m d e : Nat} {Γ : List (HF.Formula n)} {Δ : List (HF.Formula m)}
  {f : Fin n → Fin m} {x y z t : Fin n}
private def previous (z x y : Fin n) : HF.Formula n :=
  .all (.imp (.mem 0 z.succ) (.imp (.mem 0 y.succ) (.mem 0 x.succ)))

open GraphKit (depth depth_rename depth_and)

local macro "compare_cost" : tactic =>
  `(tactic| (simp only [price, R, contrast, prior, previous, ordinalFormula, transitiveFormula,
    closed, reverseLaw, beforeF, progressiveF, inductionF, outer, inner,
    depth_rename, depth_and, depth]; decide))

private theorem included (o : Pr Γ (ordinalFormula y) 0) (a : Pr Γ (.mem z y) 0)
    (ih : Pr Γ (previous z x y) 0) : Pr Γ (subset z x) 37 := by
  let Δ := HF.Formula.mem 0 z.succ :: Γ.map (rename Fin.succ)
  have i : Force.extend Fin.succ Γ Δ := Order.added _ _
  have mz : Pr Δ (.mem 0 z.succ) 0 := take List.mem_cons_self
  have my := trans (x:=y.succ) (y:=z.succ) (move i o) (move i a) mz
  have p := ap (specialize (move i ih) 0 (by compare_cost)) mz
  exact (ap p my).impI.allI.enlarge (by compare_cost) le_rfl

private theorem reverseInclusion (A : Logic Γ) (h : Pr Γ (prior x) 0)
    (a : Pr Γ (ordinalFormula x) 0) (b : Pr Γ (ordinalFormula y) 0)
    (no : Pr Γ (.imp (.mem x y) .bot) 0) : Pr Γ (subset y x) 200 := by
  let Δ := (HF.Formula.mem 0 x.succ).imp .bot :: HF.Formula.mem 0 y.succ ::
    previous 0 x.succ y.succ :: Γ.map (rename Fin.succ)
  have i : Force.extend Fin.succ Γ Δ :=
    fun _ j => .tail _ (.tail _ (.tail _ (List.mem_map_of_mem j)))
  have outside : Pr Δ (.imp (.mem 0 x.succ) .bot) 0 := take List.mem_cons_self
  have member : Pr Δ (.mem 0 y.succ) 0 := take (.tail _ List.mem_cons_self)
  have old : Pr Δ (previous 0 x.succ y.succ) 0 := take (.tail _ (.tail _ List.mem_cons_self))
  have oy : Pr Δ (ordinalFormula y.succ) 0 := move i b
  have oz := memberOrdinal oy member
  have l := included oy member old
  have r := contained (A.map i) (x:=x.succ) (z:=0) (move i h) (move i a) oz outside
  have same := fromSubsets (A.map i) l r
  have bad := ap (move i no) (transfer (A.map i) same member)
  have progress := bad.impI.classical.impI.impI.allI.enlarge (r:=R)
    (by compare_cost) le_rfl
  have ind : Pr Γ (.imp (.all ((previous 0 x.succ y.succ).imp
      (.imp (.mem 0 y.succ) (.mem 0 x.succ)))) (subset y x)) 4 :=
    ((A.ind.allE y).allE x).enlarge (r:=R) (of_decide_eq_true rfl) le_rfl
  exact pad (ap ind progress) (by decide)

private theorem atOrdinal (A : Logic Γ) (h : Pr Γ (prior x) 0)
    (a : Pr Γ (ordinalFormula x) 0) : Pr Γ (.all ((ordinalFormula 0).imp
      (.imp ((HF.Formula.mem x.succ 0).imp .bot)
        (.imp ((HF.Formula.mem 0 x.succ).imp .bot) (.eq x.succ 0))))) 242 := by
  let Δ := (HF.Formula.mem 0 x.succ).imp .bot :: (HF.Formula.mem x.succ 0).imp .bot ::
    ordinalFormula 0 :: Γ.map (rename Fin.succ)
  have i : Force.extend Fin.succ Γ Δ :=
    fun _ j => .tail _ (.tail _ (.tail _ (List.mem_map_of_mem j)))
  have o : Pr Δ (ordinalFormula 0) 0 := take (.tail _ (.tail _ List.mem_cons_self))
  have n : Pr Δ (.imp (.mem x.succ 0) .bot) 0 := take (.tail _ List.mem_cons_self)
  have m : Pr Δ (.imp (.mem 0 x.succ) .bot) 0 := take List.mem_cons_self
  have ih : Pr Δ (prior x.succ) 0 := move i h
  have ox : Pr Δ (ordinalFormula x.succ) 0 := move i a
  have l := contained (A.map i) ih ox (pad o (by decide)) m
  have r := reverseInclusion (A.map i) ih ox o n
  exact (fromSubsets (A.map i) l r).impI.impI.impI.allI.enlarge
    (by compare_cost) (by decide)

private theorem progressAt (A : Logic Γ) (h : Pr Γ (prior x) 0) : Pr Γ (contrast x) 270 := by
  have r : Pr Γ (.imp (.mem x x) .bot) 30 := by
    have i := Force.addContext Γ (.mem x x)
    have t : Pr _ (contrast x) 3 :=
      ap (specialize (move i h) x (by compare_cost)) (take (d:=0) List.mem_cons_self)
    exact (ap (t.left (by compare_cost)) (take (d:=0) List.mem_cons_self)).impI.enlarge
      (by compare_cost) le_rfl
  have i := Force.addContext Γ (ordinalFormula x)
  have t := atOrdinal (A.map i) (x:=x) (move i h) (take (d:=0) List.mem_cons_self)
  exact pad (r.andI (t.impI.enlarge (by compare_cost) le_rfl)
    (by compare_cost)) (by decide)

theorem universal (A : Logic Γ) (h : Pr Γ (rename (two x y) (inductionF outer)) 0) :
    Pr Γ (.all (contrast 0)) 277 := by
  have i := Order.added (prior (0 : Fin (n+1))) Γ
  have t := progressAt (A.map i) (x:=0) (take (d:=0) List.mem_cons_self)
  exact ap h (t.impI.allI.enlarge (by compare_cost) le_rfl)

end Q5Bounds.Frontend.SetProof.Measure.Seed.Support.Pick.Comparison
end
