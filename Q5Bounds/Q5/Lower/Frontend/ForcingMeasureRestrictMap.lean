import Q5Bounds.Q5.Lower.Frontend.ForcingMeasureRestrictTransfer
/-! # Restriction of maps and bijections

In a counterexample to functionality or injectivity, each of the three
quantified objects occurs in an entry of the old graph. Recover it from
that entry, even if it is bound before the other two objects. -/
set_option pp.maxSteps 1300
noncomputable section
namespace Q5Bounds.Frontend.SetProof.Measure.Restrict
open Q5Bounds.Q5.Lower
open LaverWA0 VonNeumannArithmetic
open CodeInduction
open Q5Bounds.Choice.Relativize (rel)
open SetArithmetic (rename)
open GraphKit (depth depth_and depth_ex depth_rename)
open Seed.Support (Env)
open Order.AtRank (extra)
open private Line.rename_and Line.rename_comp Line.rename_ex
  from Q5Bounds.Q5.Lower.Frontend.CodeLineTheory

variable {r n m d e k : Nat} {Γ : List (HF.Formula n)} {Δ : List (HF.Formula m)}
  {f : Fin n → Fin m} {U x y z a b c : Fin n} {P Q : HF.Formula n}
  {σ : Fin r → Fin n} {i j l : Fin r} {p q : HF.Formula r} {v : HF.Formula (r+1)}

open Superhuge
open Q5Bounds.Theory (ordinalFormula transitiveFormula)

theorem Abs.both (a : Abs p) (b : Abs q) : Abs (both p q) := (a.imp b).and (b.imp a)

theorem Abs.forMem (l : Fin r) (a : Abs v) : Abs (.all (.imp (.mem 0 l.succ) v)) :=
  Abs.all (Guard.antiLeft (Guard.mem (Nat.succ_pos l.val))) ((Abs.mem _ _).imp a)

theorem Abs.subset (i j : Fin r) : Abs (subset i j) :=
  Abs.forMem i (Abs.mem _ _)

theorem Abs.transitive (i : Fin r) : Abs (transitiveFormula i) :=
  Abs.forMem i (Abs.forMem 0 (Abs.mem 0 i.succ.succ))

theorem Abs.ordinal (i : Fin r) : Abs (ordinalFormula i) :=
  (Abs.transitive i).and (Abs.forMem i (Abs.transitive 0))

theorem Abs.exMem (l : Fin r) (a : Abs v) : Abs (ex (andF (.mem 0 l.succ) v)) :=
  Abs.exists (Guard.left (Guard.mem (Nat.succ_pos l.val))) ((Abs.mem _ _).and a)

attribute [local irreducible] Guard

theorem Abs.functional (i : Fin r) : Abs (functional i) := by
  unfold VonNeumannArithmetic.functional
  refine Abs.all (Guard.antiAll (i:=0) (Guard.antiAll (Guard.antiLeft
    (Guard.first (i:=i.succ.succ.succ) (j:=2) (l:=1)
      (Nat.succ_le_succ (Nat.succ_le_succ (Nat.succ_pos i.val))))))) ?_
  refine Abs.all (Guard.antiAll (i:=0) (Guard.antiLeft
    (Guard.second (i:=i.succ.succ.succ) (j:=2) (l:=1)
      (Nat.succ_le_succ (Nat.succ_pos _))))) ?_
  refine Abs.all (Guard.antiRight (Guard.antiLeft
    (Guard.second (i:=i.succ.succ.succ) (j:=2) (l:=0) (Nat.succ_pos _)))) ?_
  exact (Abs.entry _ _ _).imp ((Abs.entry _ _ _).imp (Abs.eq _ _))

theorem Abs.mapOn (g i j : Fin r) : Abs (mapOn g i j) := by
  unfold Superhuge.mapOn
  refine (Abs.functional g).and ((Abs.forMem i (Abs.exMem j.succ (Abs.entry g.succ.succ 1 0))).and
    (Abs.forMem g ?_))
  refine Abs.exists (Guard.exists (i:=0) (k:=1) (Guard.left
    (Guard.mem (j:=i.succ.succ.succ) (Nat.succ_le_succ (Nat.succ_pos _))))) ?_
  exact Abs.exists (Guard.right (Guard.left (Guard.mem (j:=j.succ.succ.succ) (Nat.succ_pos _))))
    ((Abs.mem _ _).and ((Abs.mem _ _).and (Abs.ordered _ _ _)))

theorem Abs.bijective (g i j : Fin r) : Abs (bijective g i j) := by
  unfold Superhuge.bijective
  refine (Abs.mapOn g i j).and ((Abs.forMem j (Abs.exMem i.succ (Abs.entry g.succ.succ 0 1))).and ?_)
  refine Abs.all (Guard.antiAll (i:=0) (Guard.antiAll (Guard.antiLeft
    (Guard.first (i:=g.succ.succ.succ) (j:=2) (l:=0)
      (Nat.succ_le_succ (Nat.succ_le_succ (Nat.succ_pos g.val))))))) ?_
  refine Abs.all (Guard.antiAll (i:=0) (Guard.antiRight (Guard.antiLeft
    (Guard.first (i:=g.succ.succ.succ) (j:=1) (l:=0)
      (Nat.succ_le_succ (Nat.succ_pos _)))))) ?_
  refine Abs.all (Guard.antiLeft (Guard.second (i:=g.succ.succ.succ) (j:=2) (l:=0)
    (Nat.succ_pos _))) ?_
  exact (Abs.entry _ _ _).imp ((Abs.entry _ _ _).imp (Abs.eq _ _))

end Q5Bounds.Frontend.SetProof.Measure.Restrict
end
