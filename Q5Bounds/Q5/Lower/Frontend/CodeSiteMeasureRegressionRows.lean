import Q5Bounds.Q5.Lower.Frontend.CodeSiteMeasureRegionTrace

/-! # Evaluating a transferred regressive graph at the seed

A hit may use a different image of the set from the one used by the
transfer. Functionality puts the seed in the chosen image. Regression
there supplies the value, and the actual trace row supplies its witness.
-/
noncomputable section
namespace Q5Bounds.Frontend.SetProof.Search.Reflection.Operation.Forward.Joint.Lookup.Listing.SeedTests
open Q5Bounds.Q5.Lower
open LaverWA0 VonNeumannArithmetic
open CodeInduction
open Measure (Pr take ap move specialize)
open Measure.Seed
open Superhuge (subset mapOn notF)
open SetArithmetic (rename two three)
open GraphKit (depth)
open Force (Pf T Site tr Bundle pad carry comp named)
open private Force.trRename from Q5Bounds.Q5.Lower.Frontend.CodeSetForceProof
attribute [local irreducible] Force.tr

variable {n m d h : Nat} {Γ : List (HF.Formula n)} {Δ : List (HF.Formula m)}
  {w : Site n} {p q J s a g a' g' : Fin n} {ρ : Fin 7 → Fin n} {f : Fin n → Fin m}

/-- Identify a hit with membership in a given image by functionality. -/
theorem hitOnRow (eq : Order.EqEnv Γ) (fn : Pr Γ (functional J) 0)
    (row : Pr Γ (entry J a a') 0) (yes : Pr Γ (hit J s a) 0) :
    Pr Γ (.mem s a') 85 := by
  let P := andF (entry J.succ a.succ 0) (.mem s.succ 0)
  let Θ := P :: Γ.map (rename Fin.succ)
  have e := Order.added P Γ
  have f : Pr Θ (functional J.succ) 0 := move e fn
  have r : Pr Θ (entry J.succ a.succ a'.succ) 0 := move e row
  have t : Pr Θ P 0 := take List.mem_cons_self
  have use : Pr Θ (.imp (entry J.succ a.succ 0)
      (.imp (entry J.succ a.succ a'.succ) (.eq 0 a'.succ))) 6 :=
    specialize (specialize (specialize f a.succ (of_decide_eq_true rfl)) 0
      (of_decide_eq_true rfl)) a'.succ (of_decide_eq_true rfl)
  have same := ap (ap use (t.left (of_decide_eq_true rfl))) r
  have id := Order.AtRank.refl (k:=Measure.R) (by decide) (eq.map e) s.succ
  have mem := ap (Order.AtRank.mem (by decide) (eq.map e) id same)
    (t.right (of_decide_eq_true rfl))
  have found : Pr Γ (ex P) 0 := yes
  exact found.exE (q:=.mem s a') mem (of_decide_eq_true rfl) (of_decide_eq_true rfl)

namespace Regression
open Q5Bounds.Frontend.SetProof.Order (closed)

private theorem traceOnRow {t : Fin n} (row : Pr Γ (entry J g g') 0)
    (value : Pr Γ (entry g' s t) 24) : Pr Γ (traceEntry J s g t) 60 := by
  let Q := andF (entry J.succ g.succ 0) (entry 0 s.succ t.succ)
  have pair := row.andI value (by regress_bound)
  exact Deriv.exI (p:=Q) g' pair (by unfold Q; regress_bound)

private theorem readRegression (row : Pr Γ (entry J g g') 0)
    (reg : Pr Γ (regressiveAt a' g') 0) (mem : Pr Γ (.mem s a') 85) :
    Pr Γ (seedValue J s g) 144 := by
  let P := andF (.mem 0 s.succ) (entry g'.succ s.succ 0)
  let Θ := P :: Γ.map (rename Fin.succ)
  have atS : Pr Γ (.imp (.mem s a') (ex P)) 2 :=
    specialize reg s (of_decide_eq_true rfl)
  have found : Pr Θ P 0 := take List.mem_cons_self
  have r : Pr Θ (entry J.succ g.succ g'.succ) 0 := move (Order.added P Γ) row
  have value := traceOnRow (t:=0) (s:=s.succ) r (found.right (by regress_bound))
  let Q := andF (.mem 0 s.succ) (traceEntry J.succ s.succ g.succ 0)
  have witness : Pr Θ Q 84 :=
    (found.left (by regress_bound)).andI value (by regress_bound)
  have exQ := witness.exFresh (by unfold Q; regress_bound)
  exact (ap atS mem).exE (q:=ex Q) exQ (by unfold P; regress_bound)
    (by unfold Q; regress_bound)

-- The common tuple names J, s, A, g, the image of A and the image of g.
private def tests : List (HF.Formula 6) :=
  [closed 6 Order.eqRefl, closed 6 Order.eqSymm, closed 6 Order.eqTrans, closed 6 Order.eqMem,
   functional 0, entry 0 2 4, entry 0 3 5, regressiveAt 4 5, hit 0 1 2]

private theorem small : ∀ q ∈ tests, depth q ≤ 2^220 := by
  simp only [tests,List.forall_mem_cons,List.not_mem_nil,IsEmpty.forall_iff,implies_true,and_true]
  decide +kernel

private theorem evaluate : Pr tests (seedValue 0 1 3) 144 := by
  have eq : Order.EqEnv tests :=
    ⟨List.get_mem tests (0 : Fin 9),List.get_mem tests (1 : Fin 9),
      List.get_mem tests (2 : Fin 9),List.get_mem tests (3 : Fin 9)⟩
  have mem := hitOnRow (J:=0) (a:=2) (a':=4) (s:=1) eq
    (take (List.get_mem tests (4 : Fin 9))) (take (List.get_mem tests (5 : Fin 9)))
    (take (List.get_mem tests (8 : Fin 9)))
  exact readRegression (g':=5) (take (List.get_mem tests (6 : Fin 9)))
    (take (List.get_mem tests (7 : Fin 9))) mem

open private closedAt from Q5Bounds.Q5.Lower.Frontend.CodeSiteMeasureTestReflect

theorem atImages (laws : Force.Laws Γ w) (eq : ForcedUnique.Equalities Γ w p h)
    (vp : Pf Γ (Force.valid w p) T) (room : 2*T ≤ h)
    (nJ : Pf Γ (named w J) T) (ns : Pf Γ (named w s) T)
    (na : Pf Γ (named w a) T) (ng : Pf Γ (named w g) T)
    (na' : Pf Γ (named w a') T) (ng' : Pf Γ (named w g') T)
    (fn : Pf Γ (tr w p (fun _ => J) (functional (0 : Fin 1))) h)
    (left : Pf Γ (tr w p (three J a a') (entry 0 1 2)) h)
    (right : Pf Γ (tr w p (three J g g') (entry 0 1 2)) h)
    (law : Pf Γ (tr w p (two a' g') (regressiveAt 0 1)) h)
    (yes : Pf Γ (tr w p (three J s a) (hit 0 1 2)) h) :
    Pf Γ (tr w p (three J s g) (seedValue 0 1 2)) (h+2880) := by
  let σ : Fin 6 → Fin n := Fin.cases J (Fin.cases s (Fin.cases a (three g a' g')))
  have env : Bundle.Ready Γ w p σ tests h := by
    refine ⟨⟨fun q m => ?_⟩,vp,Fin.cases nJ (Fin.cases ns (Fin.cases na
      (Fin.cases ng (Fin.cases na' (fun _ => ng')))))⟩
    simp only [tests,List.mem_cons,List.not_mem_nil,or_false] at m
    rcases m with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
    · exact closedAt eq.refl
    · exact closedAt eq.symm
    · exact closedAt eq.trans
    · exact closedAt eq.mem
    · rw [show functional (0 : Fin 6) = rename (fun _ => 0) (functional (0 : Fin 1))
        from rfl,Force.trRename]
      exact fn
    · rw [show entry (0 : Fin 6) 2 4 = rename (three 0 2 4) (entry 0 1 2)
        from rfl,Force.trRename,SetArithmetic.three_map]
      exact left
    · rw [show entry (0 : Fin 6) 3 5 = rename (three 0 3 5) (entry 0 1 2)
        from rfl,Force.trRename,SetArithmetic.three_map]
      exact right
    · rw [show regressiveAt (4 : Fin 6) 5 = rename (two 4 5) (regressiveAt 0 1)
        from rfl,Force.trRename,SetArithmetic.two_map]
      exact law
    · rw [show hit (0 : Fin 6) 1 2 = rename (three 0 1 2) (hit 0 1 2)
        from rfl,Force.trRename,SetArithmetic.three_map]
      exact yes
  have out := env.force evaluate le_rfl small laws room
  rw [show seedValue (0 : Fin 6) 1 3 = rename (three 0 1 3) (seedValue 0 1 2)
    from rfl,Force.trRename,SetArithmetic.three_map] at out
  exact out

end Regression
end Q5Bounds.Frontend.SetProof.Search.Reflection.Operation.Forward.Joint.Lookup.Listing.SeedTests
end
