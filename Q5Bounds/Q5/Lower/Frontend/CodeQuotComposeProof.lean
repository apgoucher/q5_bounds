import Q5Bounds.Q5.Lower.Frontend.CodeQuotComposeMatch

/-! # A bisimulation certificate for the composite class -/
noncomputable section
namespace Q5Bounds.Frontend.CodeInduction.Quot
open LaverWA0 YesMetaZFC.Logic YesMetaZFC.Logic.FirstOrder
open CutoffCompactness ScopeCalculus MoveLive
open Source (Deduction)
open Proof
variable {F : Ctx} {Γ : Assumptions F} {k d : Nat}

open Graph
namespace Compose
variable {G : Ctx} {a b c : C F} {x y z u v w : R F}

private theorem matchesRight (p : Pairs Γ 150) (h : Deduction Γ (law a b c) 6000 192)
    (f : Deduction Γ (forth a x y) 6000 248)
    (g : Deduction Γ (forth b y z) 6000 248) :
    Deduction Γ (forth c x z) 6000 1550 := by
  let q := lit .here (up x)
  let Δ := q :: liftHyps .raw Γ
  have l : Deduction Δ q 6000 300 := (Deduction.hyp .here).enlarge (by decide) (by decide)
  have r := (f.lift .raw).weaken q
  have s := (g.lift .raw).weaken q
  rw [weaken,rForth] at r s
  have w := followRight (r.enlarge le_rfl (by decide)) l
  have m := relayRight ((liftPairs .raw p).weaken q) ((liftLaw h).weaken q) w s
  apply m.intro.allI.enlarge
  · simp only [q,formulaRank,litRank,rightRank]
    decide
  · decide

private theorem matchesLeft (p : Pairs Γ 150) (h : Deduction Γ (law a b c) 6000 192)
    (f : Deduction Γ (back a x y) 6000 248)
    (g : Deduction Γ (back b y z) 6000 248) :
    Deduction Γ (back c x z) 6000 1550 := by
  let q := lit .here (up z)
  let Δ := q :: liftHyps .raw Γ
  have l : Deduction Δ q 6000 300 := (Deduction.hyp .here).enlarge (by decide) (by decide)
  have r := (f.lift .raw).weaken q
  have s := (g.lift .raw).weaken q
  rw [weaken,rBack] at r s
  have w := followLeft (s.enlarge le_rfl (by decide)) l
  have m := relayLeft ((liftPairs .raw p).weaken q) ((liftLaw h).weaken q) w r
  apply m.intro.allI.enlarge
  · simp only [q,formulaRank,litRank,leftRank]
    decide
  · decide

private theorem viaMiddle (p : Pairs Γ 150) (h : Deduction Γ (law a b c) 6000 192)
    (f : Deduction Γ (Graph.sound a) 6000 190)
    (g : Deduction Γ (Graph.sound b) 6000 190)
    (e : Deduction Γ (between a b x z y) 0 0) :
    Deduction Γ ((forth c x z).conj (back c x z)) 6000 1560 := by
  unfold between at e
  have l := advance (f.enlarge le_rfl (by decide)) (e.left.enlarge
    (by simp only [formulaRank,edgeRank]; decide) (by decide))
  have r := advance (g.enlarge le_rfl (by decide)) (e.right.enlarge
    (by simp only [formulaRank,edgeRank]; decide) (by decide))
  have t := matchesRight p h (l.left.enlarge (by
    simp only [formulaRank,forthRank,backRank]
    decide) (by decide)) (r.left.enlarge (by
    simp only [formulaRank,forthRank,backRank]
    decide) (by decide))
  have s := matchesLeft p h (l.right.enlarge (by
    simp only [formulaRank,forthRank,backRank]
    decide) (by decide)) (r.right.enlarge (by
    simp only [formulaRank,forthRank,backRank]
    decide) (by decide))
  apply (t.andI s).enlarge
  · simp only [formulaRank,forthRank,backRank]
    decide
  · decide

private theorem newStep (x z : R F) (p : Pairs Γ 147)
    (h : Deduction Γ (law a b c) 6000 189)
    (f : Deduction Γ (Graph.sound a) 6000 187)
    (g : Deduction Γ (Graph.sound b) 6000 187) :
    Deduction Γ (Graph.step c x z) 6000 1570 := by
  let q := Graph.edge c x z
  let Δ := q :: Γ
  let t := between (up a) (up b) (up x) (up z) .here
  let Θ := t :: liftHyps .raw Δ
  have e : Deduction Δ q 0 0 := .hyp .here
  have m := readEdge ((h.weaken q).enlarge le_rfl (by decide)) e
  unfold link at m
  let goal := (forth c x z).conj (back c x z)
  have v : Deduction Θ (goal.weakenFree Kind.raw) 6000 1560 := by
    erw [weaken,rConj,rForth,rBack]
    exact viaMiddle ((liftPairs .raw (p.weaken q)).weaken t)
      ((liftLaw (h.weaken q)).weaken t) ((liftSound .raw (f.weaken q)).weaken t)
      ((liftSound .raw (g.weaken q)).weaken t) (y := .here) (.hyp .here)
  apply (m.exE (q := goal) v).intro.enlarge
  · simp only [goal,q,formulaRank,edgeRank,forthRank,backRank,betweenRank]
    decide
  · decide

theorem newSound (p : Pairs Γ 145)
    (h : Deduction Γ (law a b c) 6000 187)
    (f : Deduction Γ (Graph.sound a) 6000 185)
    (g : Deduction Γ (Graph.sound b) 6000 185) :
    Deduction Γ (Graph.sound c) 6000 1580 := by
  have m := newStep (up .here) .here (liftPairs .raw (liftPairs .raw p))
    (liftLaw (liftLaw h)) (liftSound .raw (liftSound .raw f)) (liftSound .raw (liftSound .raw g))
  apply m.allI.allI.enlarge
  · simp only [formulaRank_all,stepRank]
    decide
  · decide

theorem newPacket (p : Pairs Γ 145)
    (h : Deduction Γ (law a b c) 6000 187)
    (f : Deduction Γ (packet a x y) 6000 180)
    (g : Deduction Γ (packet b y z) 6000 180) :
    Deduction Γ (packet c x z) 16000 1600 := by
  unfold packet at f g
  have fa := f.left.enlarge (show _ ≤ 6000 by
    simp only [formulaRank,soundRank,edgeRank]
    decide) (show _ ≤ 185 by decide)
  have gb := g.left.enlarge (show _ ≤ 6000 by
    simp only [formulaRank,soundRank,edgeRank]
    decide) (show _ ≤ 185 by decide)
  have u := newSound p h fa gb
  have m := insertEdge (p.enlarge le_rfl (by decide)) (h.enlarge le_rfl (by decide))
    (f.right.enlarge (by simp only [formulaRank,soundRank,edgeRank]; decide) (by decide))
    (g.right.enlarge (by simp only [formulaRank,soundRank,edgeRank]; decide) (by decide))
  apply (u.andI m).enlarge
  · simp only [formulaRank,soundRank,edgeRank]
    decide
  · decide

end Compose
end Q5Bounds.Frontend.CodeInduction.Quot
end
