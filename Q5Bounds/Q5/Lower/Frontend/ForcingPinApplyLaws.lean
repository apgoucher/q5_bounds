import Q5Bounds.Q5.Lower.Frontend.ForcingPinApplyBase

/-! # The eight universal laws for one mixed condition -/
noncomputable section
namespace Q5Bounds.Frontend.SetProof.Prepared.Bearing.HeadSite
open Q5Bounds.Q5.Lower
open LaverWA0 VonNeumannArithmetic
open CodeInduction CodeInduction.ForcedFinish
open Source.Forcing Source.Forcing.Realize
open Q5Bounds.Choice.SetForcing
open SetArithmetic (rename two three)
open GraphKit
open Force
open private Line.rename_comp Line.rename_and
  from Q5Bounds.Q5.Lower.Frontend.CodeLineTheory

open GraphKit.Orders (cutF)
namespace Saved
/- All eight formulas share the ten free slots A, B, C, D, S, W, e, q, l, h.
In monoF the validity and cut of x come last since they can cost P each. -/

/-- Bind p, a in that order. -/
def sourceF : HF.Formula 10 :=
  .all <| .all <|
    .imp (.mem 1 3) <|
    .imp (cutF 1 10 0) <|
    .mem 0 2

/-- Bind p, a, r in that order. -/
def weakerF : HF.Formula 10 :=
  .all <| .all <| .all <|
    .imp (.mem 2 4) <|
    .imp (cutF 2 11 1) <|
    .imp (.mem 0 5) <|
    .imp (entry 7 0 2) <|
    entry 7 0 1

/-- Bind p, a, y, b in that order. -/
def commuteF : HF.Formula 10 :=
  .all <| .all <| .all <| .all <|
    .imp (.mem 3 5) <|
    .imp (entry 10 3 1) <|
    .imp (cutF 3 12 2) <|
    .imp (cutF 1 13 0) <|
    entry 10 2 0

/-- Bind t, r in that order. -/
def validF : HF.Formula 10 :=
  .all <| .all <|
    .imp (.mem 1 5) <|
    .imp (cutF 1 11 0) <|
    .mem 0 4

/-- Bind t, r, x, c in that order. -/
def monoF : HF.Formula 10 :=
  .all <| .all <| .all <| .all <|
    .imp (.mem 3 7) <|
    .imp (entry 9 3 1) <|
    .imp (cutF 3 13 2) <|
    .imp (.mem 1 7) <|
    .imp (cutF 1 13 0) <|
    entry 8 2 0

/-- Bind t, r, p in that order. -/
def downF : HF.Formula 10 :=
  .all <| .all <| .all <|
    .imp (.mem 2 6) <|
    .imp (.mem 0 4) <|
    .imp (entry 8 2 0) <|
    .imp (cutF 2 12 1) <|
    entry 7 1 0

/-- Bind t, r, p, y, b in that order. -/
def upF : HF.Formula 10 :=
  .all <| .all <| .all <| .all <| .all <|
    .imp (.mem 4 8) <|
    .imp (.mem 2 6) <|
    .imp (entry 11 2 1) <|
    .imp (cutF 4 14 3) <|
    .imp (cutF 1 14 0) <|
    .imp (entry 9 3 0) <|
    entry 10 4 0

/-- Bind p, t, y, b in that order. -/
def triggerF : HF.Formula 10 :=
  .all <| .all <| .all <| .all <|
    .imp (.mem 3 5) <|
    .imp (.mem 2 7) <|
    .imp (entry 9 2 11) <|
    .imp (entry 9 2 3) <|
    .imp (entry 10 3 1) <|
    .imp (cutF 1 13 0) <|
    .imp (entry 9 2 0) <|
    entry 9 2 1

def laws : HF.Formula 10 :=
  andF sourceF <| andF weakerF <| andF commuteF <| andF validF <|
    andF monoF <| andF downF <| andF upF triggerF

private theorem depBoth {n d k : Nat} {p q : HF.Formula n} (a : depth p ≤ d)
    (b : depth q ≤ k) : depth (andF p q) ≤ max d (k+1)+2 := by
  rw [depth_and]
  exact Nat.add_le_add_right (max_le_max a (Nat.add_le_add_right b 1)) 2

private theorem depImp {n d k : Nat} {p q : HF.Formula n} (a : depth p ≤ d)
    (b : depth q ≤ k) : depth (p.imp q) ≤ max d k+1 :=
  Nat.add_le_add_right (max_le_max a b) 1

private theorem depAll {n d : Nat} {p : HF.Formula (n+1)} (a : depth p ≤ d) :
    depth (.all p) ≤ d+1 := Nat.add_le_add_right a 1

private theorem mem {n : Nat} (x y : Fin n) : depth (.mem x y) ≤ 0 := le_rfl
private theorem depEntry {n : Nat} (x y z : Fin n) : depth (entry x y z) ≤ 24 := le_rfl

theorem lawsDepth : depth laws ≤ 120 := by
  have source : depth sourceF ≤ 90 := by
    refine le_trans (depAll (depAll (depImp (mem _ _) (depImp (Orders.dep_cut _ _ _) (mem _ _))))) ?_
    decide
  have weaker : depth weakerF ≤ 90 := by
    refine le_trans (depAll (depAll (depAll (depImp (mem _ _) (depImp (Orders.dep_cut _ _ _) (depImp (mem _ _) (depImp (depEntry _ _ _) (depEntry _ _ _)))))))) ?_
    decide
  have commute : depth commuteF ≤ 90 := by
    refine le_trans (depAll (depAll (depAll (depAll (depImp (mem _ _) (depImp (depEntry _ _ _) (depImp (Orders.dep_cut _ _ _) (depImp (Orders.dep_cut _ _ _) (depEntry _ _ _))))))))) ?_
    decide
  have valid : depth validF ≤ 90 := by
    refine le_trans (depAll (depAll (depImp (mem _ _) (depImp (Orders.dep_cut _ _ _) (mem _ _))))) ?_
    decide
  have mono : depth monoF ≤ 90 := by
    refine le_trans (depAll (depAll (depAll (depAll (depImp (mem _ _) (depImp (depEntry _ _ _) (depImp (Orders.dep_cut _ _ _) (depImp (mem _ _) (depImp (Orders.dep_cut _ _ _) (depEntry _ _ _)))))))))) ?_
    decide
  have down : depth downF ≤ 90 := by
    refine le_trans (depAll (depAll (depAll (depImp (mem _ _) (depImp (mem _ _) (depImp (depEntry _ _ _) (depImp (Orders.dep_cut _ _ _) (depEntry _ _ _)))))))) ?_
    decide
  have up : depth upF ≤ 90 := by
    refine le_trans (depAll (depAll (depAll (depAll (depAll (depImp (mem _ _) (depImp (mem _ _) (depImp (depEntry _ _ _) (depImp (Orders.dep_cut _ _ _) (depImp (Orders.dep_cut _ _ _) (depImp (depEntry _ _ _) (depEntry _ _ _)))))))))))) ?_
    decide
  have trigger : depth triggerF ≤ 90 := by
    refine le_trans (depAll (depAll (depAll (depAll (depImp (mem _ _) (depImp (mem _ _) (depImp (depEntry _ _ _) (depImp (depEntry _ _ _) (depImp (depEntry _ _ _) (depImp (Orders.dep_cut _ _ _) (depImp (depEntry _ _ _) (depEntry _ _ _)))))))))))) ?_
    decide
  exact (depBoth source (depBoth weaker (depBoth commute (depBoth valid (depBoth mono (depBoth down (depBoth up trigger))))))).trans (by decide)

end Saved

end Q5Bounds.Frontend.SetProof.Prepared.Bearing.HeadSite
end
