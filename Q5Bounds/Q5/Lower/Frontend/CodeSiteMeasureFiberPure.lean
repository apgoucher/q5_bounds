import Q5Bounds.Q5.Lower.Frontend.CodeSiteMeasureFiberBase
import Q5Bounds.Q5.Lower.Frontend.CodeSiteMeasureRegressionRows
import Q5Bounds.Q5.Lower.Frontend.ForcingMeasureSupportGraph

/-! # The fiber equation on three linked arguments

Every entry has its first coordinate in the domain of the map. Thus
the equation on b implies a rule on just b,g,i. At their three images,
functionality identifies the two witnesses of traceIndex. The image of b
then contains the seed, as required for the fiber receipt.
-/
set_option pp.maxSteps 1300
noncomputable section
namespace Q5Bounds.Frontend.SetProof.Search.Reflection.Operation.Forward.Joint.Lookup.Listing.SeedTests
open Q5Bounds.Q5.Lower
open LaverWA0 VonNeumannArithmetic
open CodeInduction
open SetArithmetic (rename two three)
open Measure.Pinned (targetSite)
open Force (Pf T Site tr named edge pad carry comp carryValid carryEdge carryTr)
open Atoms.EqLogic (memAt eqAt carryEq carryActive)
open private Listing.basis from Q5Bounds.Q5.Lower.Frontend.CodeSiteRankDown

variable {n m d : Nat} {Γ : List (HF.Formula n)} {Δ : List (HF.Formula m)}
  {f : Fin n → Fin m} {ps : List (HF.Formula 5)} {α : Fin 19 → Fin n}
  {S W M L H p q r s a g x y b u j J : Fin n} {t : Fin 6 → Fin n} {ρ : Fin 7 → Fin n}
attribute [local irreducible] Force.tr memAt eqAt
open Measure.Seed (fiberEquation fiberReceipt traceIndex hit fiber)
open Superhuge (subset mapOn notF)
open GraphKit (depth)
open private Force.trRename from Q5Bounds.Q5.Lower.Frontend.CodeSetForceProof

open Measure (Pr ap move take specialize)
open Measure.Seed.Support (Env)
open Q5Bounds.Frontend.SetProof.Order (closed)
variable {i l D z i' g' b' : Fin n}
namespace Fiber

def rule (b g i : Fin n) : HF.Formula n :=
  .all (.imp (entry g.succ 0 i.succ) (.mem 0 b.succ))

theorem makeRule (E : Env Γ) (fn : Pr Γ (mapOn g a l) 0)
    (eq : Pr Γ (fiberEquation b a g i) 0) :
    Pr Γ (rule b g i) 780 := by
  let P := entry g.succ 0 i.succ
  let Δ := P :: Γ.map (rename Fin.succ)
  have r : Pr Δ P 0 := take List.mem_cons_self
  have f : Pr Δ (mapOn g.succ a.succ l.succ) 0 := move (Order.added P Γ) fn
  have dom := Env.supported (E.next P) f r
  have m := dom.left (of_decide_eq_true rfl)
  have k : Pr (Γ.map (rename Fin.succ))
      (Superhuge.both (.mem 0 b.succ) (andF (.mem 0 a.succ) P)) 2 :=
    eq.fresh.enlarge (of_decide_eq_true rfl) le_rfl
  have back := Order.AtRank.extra P (k.right (of_decide_eq_true rfl))
  have w := ap back (m.andI r (of_decide_eq_true rfl))
  exact w.impI.allI.enlarge (of_decide_eq_true rfl) (by decide)

theorem subDomain (e : Pr Γ (fiberEquation b a g i) 0) (s : Pr Γ (subset a D) 0) :
    Pr Γ (subset b D) 120 := by
  let P := HF.Formula.mem 0 b.succ
  have k : Pr (Γ.map (rename Fin.succ)) (Superhuge.both P
      (andF (.mem 0 a.succ) (entry g.succ 0 i.succ))) 2 :=
    e.fresh.enlarge (of_decide_eq_true rfl) le_rfl
  have t := ap (Order.AtRank.extra P (k.left (of_decide_eq_true rfl)))
    (take (d:=0) List.mem_cons_self)
  have sub : Pr Γ (subset b a) 60 :=
    (t.left (of_decide_eq_true rfl)).impI.allI.enlarge (of_decide_eq_true rfl) (by decide)
  exact Measure.pad (Measure.Seed.subTrans sub s) (by decide)

private theorem unique (fn : Pr Γ (functional J) 0)
    (row : Pr Γ (entry J x y) 0) (other : Pr Γ (entry J x z) 24) :
    Pr Γ (.eq z y) 32 := by
  have use : Pr Γ (.imp (entry J x z) (.imp (entry J x y) (.eq z y))) 6 :=
    specialize (specialize (specialize fn x (of_decide_eq_true rfl)) z
      (of_decide_eq_true rfl)) y (of_decide_eq_true rfl)
  exact Measure.pad (ap (ap use other) row) (by decide)

private theorem readEntry (E : Env Γ) (fn : Pr Γ (functional J) 0)
    (row : Pr Γ (entry J g g') 0) (eq : Pr Γ (.eq z i') 32)
    (h : Pr Γ (Measure.Seed.traceEntry J s g z) 24) :
    Pr Γ (entry g' s i') 488 := by
  let P := andF (entry J.succ g.succ 0) (entry 0 s.succ z.succ)
  let Δ := P :: Γ.map (rename Fin.succ)
  have j := Order.added P Γ
  have e := E.next P
  have k : Pr Δ P 0 := take List.mem_cons_self
  have fr : Pr Δ (functional J.succ) 0 := move j fn
  have r : Pr Δ (entry J.succ g.succ g'.succ) 0 := move j row
  have first := unique (z:=0) fr r (k.left (by regress_bound))
  have last : Pr Δ (.eq z.succ i'.succ) 32 := move j eq
  have mid := Env.refl e s.succ
  have rel : Order.AtRank.Agree Measure.R Δ (three 0 s.succ z.succ)
      (three g'.succ s.succ i'.succ) 40 := by
    refine Fin.cases ?_ (Fin.cases ?_ (Fin.cases ?_ fun i => i.elim0))
    · exact ⟨Measure.pad first (by decide),Measure.pad (Env.symm e first) (by decide)⟩
    · exact ⟨Measure.pad mid (by decide),Measure.pad mid (by decide)⟩
    · exact ⟨Measure.pad last (by decide),Measure.pad (Env.symm e last) (by decide)⟩
  have trn := Order.AtRank.congr e (entry 0 1 2 : HF.Formula 3) (by decide)
    (three 0 s.succ z.succ) (three g'.succ s.succ i'.succ) rel (by decide)
  have raw : Pr Δ (entry 0 s.succ z.succ) 24 := k.right (by regress_bound)
  have good : Pr Δ (entry g'.succ s.succ i'.succ) 440 :=
    Measure.pad (ap trn raw) (by decide)
  exact h.exE (p:=P) (q:=entry g' s i') good (by unfold P; regress_bound) (by regress_bound)

private theorem readIndexAtSeed (E : Env Γ) (fn : Pr Γ (functional J) 0)
    (gr : Pr Γ (entry J g g') 0) (ir : Pr Γ (entry J i i') 0)
    (h : Pr Γ (traceIndex J s g i) 0) : Pr Γ (entry g' s i') 536 := by
  let P := andF (entry J.succ i.succ 0) (Measure.Seed.traceEntry J.succ s.succ g.succ 0)
  let Δ := P :: Γ.map (rename Fin.succ)
  have j := Order.added P Γ
  have k : Pr Δ P 0 := take List.mem_cons_self
  have fr : Pr Δ (functional J.succ) 0 := move j fn
  have r : Pr Δ (entry J.succ i.succ i'.succ) 0 := move j ir
  have sm : price P ≤ Measure.R := by unfold P; regress_bound
  have u := unique (z:=0) fr r (k.left sm)
  have r' : Pr Δ (entry J.succ g.succ g'.succ) 0 := move j gr
  have out := readEntry (s:=s.succ) (g:=g.succ) (z:=0) (i':=i'.succ) (E.next P) fr r' u (k.right sm)
  exact h.exE (p:=P) (q:=entry g' s i') out (by unfold P; regress_bound) (by regress_bound)

theorem receipt (E : Env Γ) (fn : Pr Γ (functional J) 0)
    (br : Pr Γ (entry J b b') 0) (gr : Pr Γ (entry J g g') 0) (ir : Pr Γ (entry J i i') 0)
    (law : Pr Γ (rule b' g' i') 0) (eq : Pr Γ (fiberEquation b a g i) 0) :
    Pr Γ (fiberReceipt J s a g i b) 700 := by
  let P := hit J s a
  let Q := traceIndex J s g i
  let Δ := Q :: P :: Γ
  have add {u : HF.Formula n} (h : Pr Γ u 0) : Pr Δ u 0 :=
    Order.AtRank.extra Q (Order.AtRank.extra P h)
  have t : Pr Δ Q 0 := take List.mem_cons_self
  have z := readIndexAtSeed (s:=s) (i:=i) (g:=g) ((E.push P).push Q) (add fn) (add gr) (add ir) t
  have app : Pr Δ (.imp (entry g' s i') (.mem s b')) 2 :=
    specialize (add law) s (of_decide_eq_true rfl)
  have both := (add br).andI (ap app z) (of_decide_eq_true rfl)
  have yes : Pr Δ (hit J s b) 573 :=
    Deriv.exI (p:=andF (entry J.succ b.succ 0) (.mem s.succ 0)) b'
      both (of_decide_eq_true rfl)
  have imp : Pr Γ (.imp P (.imp Q (hit J s b))) 580 :=
    yes.impI.impI.enlarge (by unfold P Q; fiber_bound) (by decide)
  exact Measure.pad (eq.andI imp (by fiber_bound)) (by decide)

end Fiber
end Q5Bounds.Frontend.SetProof.Search.Reflection.Operation.Forward.Joint.Lookup.Listing.SeedTests
end
