import Q5Bounds.Q5.Lower.Frontend.CodeSiteMeasureSupportBase
import Q5Bounds.Q5.Lower.Frontend.CodeSiteMeasureSlicePure
import Q5Bounds.Q5.Lower.Frontend.CodeSiteMeasureFiberPure

/-! # The seed lies in the image of the intersection

For each entry of the image graph, indexedness gives a short index.
At this index choose an original entry that hits the seed. The bridge
and functionality of the two graphs put the seed in the given image
value. The acceptance law now applies to the seed itself. -/
set_option pp.maxSteps 1000
noncomputable section
namespace Q5Bounds.Frontend.SetProof.Search.Reflection.Operation.Forward.Joint.Lookup.Listing.SeedTests
open Q5Bounds.Q5.Lower
open LaverWA0 VonNeumannArithmetic
open CodeInduction
open SetArithmetic (rename)
open Measure (Pr take ap move specialize pad)
open Measure.Seed (indexed inAll atEach hasHit traced sliced hit mapHit mapEach)
open private Slices.rowHit from Q5Bounds.Q5.Lower.Frontend.CodeSiteMeasureSlicePure
open private Fiber.unique from Q5Bounds.Q5.Lower.Frontend.CodeSiteMeasureFiberPure
open private Line.rename_and Line.rename_ex from Q5Bounds.Q5.Lower.Frontend.CodeLineTheory

namespace SupportedIndex

variable {n : Nat} {Γ : List (HF.Formula n)}
  {a b i g G J δ s y : Fin n}

private theorem atBridge (eq : Order.EqEnv Γ)
    (fj : Pr Γ (functional J) 0) (fg : Pr Γ (functional G) 0)
    (v : Pr Γ (value J G i a) 25) (yes : Pr Γ (hit J s a) 24)
    (row : Pr Γ (entry G i y) 0) : Pr Γ (.mem s y) 400 := by
  let P := andF (entry J.succ a.succ 0) (entry G.succ i.succ 0)
  let Θ := P :: Γ.map (rename Fin.succ)
  have e := Order.added P Γ
  have pair : Pr Θ P 0 := take List.mem_cons_self
  have f : Pr Θ (functional G.succ) 0 := move e fg
  have r : Pr Θ (entry G.succ i.succ y.succ) 0 := move e row
  have first : Pr Θ (entry J.succ a.succ 0) 24 := pair.left (by intersection_bound)
  have second : Pr Θ (entry G.succ i.succ 0) 24 := pair.right (by intersection_bound)
  have same := Fiber.unique f r second
  let H := hit J.succ s.succ a.succ
  let A := entry J.succ a.succ 0
  have inc : ∀ p ∈ Θ, p ∈ H :: A :: Θ := fun _ h => .tail _ (.tail _ h)
  have fn : Pr Θ (functional J.succ) 0 := move e fj
  have m := hitOnRow (a:=a.succ) (a':=0) (s:=s.succ)
    (((eq.map e).push A).push H) (fn.weaken inc) (take (.tail _ List.mem_cons_self))
    (take List.mem_cons_self)
  have h := move e yes
  rw [mapHit] at h
  have mem := (m.inlineProof (Order.AtRank.extra A h)).inlineProof first
  have id := Order.AtRank.refl (k:=Measure.R) (by decide) (eq.map e) s.succ
  have z := ap (Order.AtRank.mem (by decide) (eq.map e) id same) mem
  exact pad (v.exE (p:=P) (q:=.mem s y) z (by unfold P; intersection_bound) (of_decide_eq_true rfl))
    (by decide)

private theorem fromBridge (law : Pr Γ (bridge g G J) 0) (i a : Fin n) :
    Pr Γ (.imp (entry g i a) (value J G i a)) 4 := by
  have first := specialize law i (by unfold value; intersection_bound)
  simp only [rename,Order.renameEntry,value,Line.rename_ex,Line.rename_and] at first
  have second := specialize first a (by intersection_bound)
  simp only [rename,Order.renameEntry,Line.rename_ex,Line.rename_and] at second
  exact second

private theorem atEntry (eq : Order.EqEnv Γ)
    (fj : Pr Γ (functional J) 0) (fg : Pr Γ (functional G) 0)
    (short : Pr Γ (indexed G δ) 0) (law : Pr Γ (bridge g G J) 0)
    (hits : Pr Γ (atEach g δ J s) 0)
    (row : Pr Γ (entry G i y) 0) : Pr Γ (.mem s y) 500 := by
  have cut : Pr Γ (.imp (entry G i y) (.mem i δ)) 4 :=
    specialize (specialize short i (by intersection_bound)) y (by intersection_bound)
  have ask : Pr Γ (.imp (.mem i δ) (hasHit g i J s)) 2 := by
    have k := specialize hits i (by intersection_bound)
    simp only [rename,hasHit,Line.rename_ex,Line.rename_and,Order.renameEntry,mapHit] at k
    exact k
  have found := ap ask (ap cut row)
  let P := andF (entry g.succ i.succ 0) (hit J.succ s.succ 0)
  let Θ := P :: Γ.map (rename Fin.succ)
  have e := Order.added P Γ
  have a : Pr Θ P 0 := take List.mem_cons_self
  have h : Pr Θ (bridge g.succ G.succ J.succ) 0 := by
    have k := move e law
    simp only [bridge,value,rename,Line.rename_ex,Line.rename_and,Order.renameEntry] at k
    exact k
  have step := fromBridge h i.succ 0
  have out := atBridge (a:=0) (i:=i.succ) (y:=y.succ) (s:=s.succ)
    (J:=J.succ) (G:=G.succ) (eq.map e) (move e fj) (move e fg)
    (ap step (a.left (by intersection_bound))) (a.right (by intersection_bound)) (move e row)
  exact pad (found.exE (p:=P) (q:=.mem s y) out (by unfold P; intersection_bound)
    (of_decide_eq_true rfl)) (by decide)

private theorem atEvery (eq : Order.EqEnv Γ)
    (fj : Pr Γ (functional J) 0) (fg : Pr Γ (functional G) 0)
    (short : Pr Γ (indexed G δ) 0) (law : Pr Γ (bridge g G J) 0)
    (hits : Pr Γ (atEach g δ J s) 0) : Pr Γ (every s G) 510 := by
  let P := entry G.succ.succ 1 0
  let Δ := Γ.map (rename Fin.succ)
  let Θ := P :: Δ.map (rename Fin.succ)
  have j : Force.extend Fin.succ Γ Δ := fun _ h => List.mem_map_of_mem h
  have e := Force.comp j (Order.added P Δ)
  have all := move e hits
  rw [mapEach] at all
  have v := atEntry (Γ:=Θ) (s:=s.succ.succ) (G:=G.succ.succ)
    (J:=J.succ.succ) (g:=g.succ.succ) (δ:=δ.succ.succ) (y:=0) (i:=1)
    (eq.map e) (move e fj) (move e fg) (move e short) (move e law) all
    (take List.mem_cons_self)
  exact v.impI.allI.allI.enlarge (by unfold P; intersection_bound) (by decide)

theorem conclude : Measure.Pr receipt (goal 5 2 3 0 1) 10000 := by
  let Θ := atEach 3 2 0 1 :: hit 0 1 5 :: receipt
  have inc : ∀ p ∈ receipt, p ∈ Θ := fun _ h => .tail _ (.tail _ h)
  have eq : Order.EqEnv Θ :=
    ⟨inc _ (List.get_mem receipt (0 : Fin 12)),inc _ (List.get_mem receipt (1 : Fin 12)),
      inc _ (List.get_mem receipt (2 : Fin 12)),inc _ (List.get_mem receipt (3 : Fin 12))⟩
  have fj : Pr Θ (functional 0) 0 := take (inc _ (List.get_mem receipt (4 : Fin 12)))
  have fg : Pr Θ (functional 8) 0 := take (inc _ (List.get_mem receipt (5 : Fin 12)))
  have short : Pr Θ (indexed 8 2) 0 := take (inc _ (List.get_mem receipt (8 : Fin 12)))
  have br : Pr Θ (bridge 3 8 0) 0 := take (inc _ (List.get_mem receipt (9 : Fin 12)))
  have yes := atEvery (s:=1) eq fj fg short br (take List.mem_cons_self)
  have seed := hitOnRow (s:=1) (a:=5) (a':=7) eq fj
    (take (inc _ (List.get_mem receipt (7 : Fin 12)))) (take (.tail _ List.mem_cons_self))
  have law : Pr Θ (accept 6 7 8) 0 := take (inc _ (List.get_mem receipt (10 : Fin 12)))
  have step : Pr Θ (.imp (.mem 1 7) (.imp (every 1 8) (.mem 1 6))) 2 :=
    specialize law 1 (of_decide_eq_true rfl)
  have mem := ap (ap step seed) yes
  have trace := Slices.rowHit (J:=0) (a:=4) (a':=6) (s:=1)
    (take (inc _ (List.get_mem receipt (6 : Fin 12)))) mem
  have needed : Pr receipt (.imp (hit 0 1 5) (.imp (atEach 3 2 0 1) (hit 0 1 4))) 600 :=
    trace.impI.impI.enlarge (of_decide_eq_true rfl) (by decide)
  have sl : Pr receipt (sliced 4 5 2 3) 0 := take (List.get_mem receipt (11 : Fin 12))
  have result : Pr receipt (traced 4 5 2 3 0 1) 624 := sl.andI needed (of_decide_eq_true rfl)
  unfold goal
  refine pad (Deriv.exI 4 (d:=624) ?_ (of_decide_eq_true rfl)) (by decide)
  exact result

end SupportedIndex
end Q5Bounds.Frontend.SetProof.Search.Reflection.Operation.Forward.Joint.Lookup.Listing.SeedTests
end
