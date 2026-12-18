import Q5Bounds.Q5.Lower.Frontend.ForcingGraphIndexScope
import Q5Bounds.Q5.Lower.Frontend.ForcingGraphGapApply

/-! # The first level belongs to its image

The owner L is marked below r. This need not mark it below q.
Transfer Y ∈ R back to L ∈ W first. Open that quotient membership
once and retain its literal representative while passing from W to Y.
-/
noncomputable section
namespace Q5Bounds.Frontend.SetProof.GraphCollect.Assemble.Gap.Early
open Q5Bounds.Q5 Q5Bounds.Q5.Lower
open LaverWA0 YesMetaZFC.Logic YesMetaZFC.Logic.FirstOrder
open CutoffCompactness ScopeCalculus MoveLive
open Source (Deduction)
open Source.Forcing.Realize.Critical
open CodeInduction CodeInduction.Quot
open RawAccessibleNames (guard)
open Proof
open RawUnion (Idx lower)
open Uniform (inputScope)
open Graph (C up)
open GraphKit (ambient depth Clause levelFormula stageAbove boundedStage)
open ForcedFinish.Link.Accept.Natural (ambientCost)
open ForcedFinish.Link (both)
open VonNeumannArithmetic (entry andF)
open Force (K)
open Stored (H D J imageOf six)
open GraphKit.Premise (aboveOmega)
open RawCollect (guardRank)
open Source.Forcing.Realize (dcStage)
variable {F : Ctx} {Γ : Assumptions F} {d h k n : Nat}
  {a c t : Idx F}

namespace Index
open GraphKit (rankFormula)
open SetArithmetic (two)
open private Stored.guardedForall from Q5Bounds.Q5.Lower.Frontend.ForcingGraphFunction
open private Stored.grow from Q5Bounds.Q5.Lower.Frontend.ForcingGraphEdgeBackRow
variable {G : Ctx} {x y u v e b : Idx F}

open private Stored.putMember from Q5Bounds.Q5.Lower.Frontend.ForcingGraphGapDomain

open Compose (atRaw rIff rConj)
open private Quot.moveMem from Q5Bounds.Q5.Lower.Frontend.CodeQuotient
open private Stored.readMember from Q5Bounds.Q5.Lower.Frontend.ForcingGraphDown
open Measure.Pinned (registered)
open Force (Pf get)
open GraphKit (Test standard)
open private Q5Bounds.Q5.Lower.GraphKit.transitivity from Q5Bounds.Q5.Lower.GraphFacts

private def memberInputs : List (HF.Formula 5) :=
  [registered 0 (.move (.mem 0 1 : HF.Formula 2)), entry 0 1 2, entry 0 3 4, .mem 2 4]

private theorem backwards : Pf memberInputs (.mem 1 3) 125 := by
  have p := applyTwo (P:=.mem 0 1) (E:=0) (x:=1) (y:=2) (u:=3) (v:=4)
    (Γ:=memberInputs) (h:=0) (d:=0) (by decide) (get (.head _))
    (get (.tail _ (.head _))) (get (.tail _ (.tail _ (.head _))))
  have i : Pf memberInputs ((HF.Formula.mem 2 4).imp (.mem 1 3)) 124 :=
    p.right (of_decide_eq_true rfl)
  exact Force.ap i (get (d:=0) (.tail _ (.tail _ (.tail _ (.head _)))))

private def args : Fin 5 → Idx (.raw :: env) :=
  Fin.cases (up E) (Fin.cases (up L) (SetArithmetic.three Third.Y (up W) (up R)))

private theorem beforeRanks : D Third.scope (mem (up L) (up W)) (2^253+1200) := by
  have prior₀ := ((Prior.initial.enter first).enter second).enter Third.law
  have g := (lowerScope.lift.weaken Third.law).m.l
  have y : D Third.scope (mem Third.Y (up R)) 21000 :=
    Stored.grow (Stored.putMember (Stored.grow Third.literal (k:=20502))
      (Stored.reflexive g (by decide) (Stored.grow Third.live (k:=20500))))
  have a := (Early.arrow.lift .raw).weaken Third.law
  rw [Compose.weaken,Stored.rJ] at a
  have t : Stored.S Third.scope args memberInputs (2^253+1000) := by
    have h : ∀ i, H Third.scope (args i) (2^253+1000) :=
      Fin.cases (Stored.grow prior₀.graph)
        (Fin.cases (Stored.grow ((liveL.lift .raw).weaken Third.law))
          (Fin.cases (Stored.grow Third.live)
            (Fin.cases (Stored.grow ((liveW.lift .raw).weaken Third.law))
              (Fin.cases (Stored.grow prior₀.region) fun j => j.elim0))))
    refine ⟨h,?_⟩
    intro p hp
    rw [Line.read_ambient]
    simp only [memberInputs,List.mem_cons,List.not_mem_nil,or_false] at hp
    rcases hp with rfl|rfl|rfl|rfl
    · rw [registered,Local.ambientRename]; exact Stored.grow prior₀.tests.relate
    · rw [Stored.readEntry]; exact Stored.grow Third.arrow
    · rw [Stored.readEntry]; exact Stored.grow a
    · rw [Stored.readMember]; exact Stored.grow y
  have r := backwards.transport le_rfl t
  rw [Line.read_ambient,Stored.readMember] at r
  exact Stored.grow r

private theorem sectionLaw (law : D Γ (sectionAt a c) 500) (t : Idx F) :
    D Γ ((lit t a).iff ((lower t c).conj (guard (nm t)))) 505 := by
  unfold sectionAt at law
  have j := law.allE (nm t)
  rw [atRaw,rIff,rConj] at j
  exact j.enlarge (of_decide_eq_true rfl) (by decide)

open private fwd from Q5Bounds.Q5.Lower.Frontend.CodeCoordOrder

private theorem putHigher (l : D Γ (sectionAt a x) 500) (r : D Γ (sectionAt b y) 500)
    (low : D Γ (lit t a) 24)
    (rise : D Γ (lower t x) 520 → D Γ (lower t y) 700) :
    D Γ (lit t b) 750 := by
  have m := (fwd (sectionLaw l t)).mp low
  have low₀ (a b : Idx F) : formulaRank (lower a b) = 0 := rfl
  have k : D Γ (lower t x) 520 := by
    apply m.left.enlarge _ (by decide)
    simp only [formulaRank,guardRank,low₀,Graph.litRank,K]; omega
  have p : H Γ t 520 := by
    apply m.right.enlarge _ (by decide)
    simp only [formulaRank,guardRank,low₀,Graph.litRank,K]; omega
  apply ((sectionLaw r t).backward.mp ((rise k).andI p)).enlarge _ (by decide)
  simp only [formulaRank,guardRank,low₀,Graph.litRank,K]; omega

private abbrev witness := lit (.here : Idx (.raw :: .raw :: env)) (up (up W))
private abbrev inside := witness :: liftHyps .raw Third.scope

private theorem rise (s : D inside (lower .here (up (up w))) 520) :
    D inside (lower .here (up (up q))) 700 := by
  have ht : Test.deduction Q5Bounds.Q5.Lower.GraphKit.transitivity ∈ standard requests :=
    List.mem_append_left _ (.tail _ (.tail _ (.head _)))
  have mid : Deduction context (below Local.leftCut image) 5961 113 :=
    initialFacts.left.left.right.left.right.enlarge (by decide +kernel) le_rfl
  have a := (((mid.lift .raw).weaken Local.GraphDomain.packet).lift .raw).weaken
    (roster classKey .here)
  have b := (((a.lift .raw).weaken first).lift .raw).weaken second
  have edge : Deduction inside (lower (up (up w)) (up (up q))) 5961 125 :=
    ((((b.lift .raw).weaken Third.law).lift .raw).weaken witness)
  have st : Deduction context (Formula.forallFreeTop (σ:=language) Kind.raw
      ((lower .here (up initialW)).imp
       ((lower (up initialW) (up initialQ)).imp (lower .here (up initialQ))))) 5961 110 := by
    apply (((test ht).allEBound image).allEBound Local.leftCut).enlarge
    all_goals decide +kernel
  have h := (((st.lift .raw).weaken Local.GraphDomain.packet).lift .raw).weaken
    (roster classKey .here)
  have j := (((h.lift .raw).weaken first).lift .raw).weaken second
  have m := (((j.lift .raw).weaken Third.law).lift .raw).weaken witness
  have p : Deduction inside ((lower .here (up (up w))).imp
      ((lower (up (up w)) (up (up q))).imp (lower .here (up (up q))))) 5961 130 := by
    apply (m.allEBound top).enlarge
    all_goals decide +kernel
  exact ((p.mp s).mp edge).enlarge (of_decide_eq_true rfl) (by decide)

private def sends (a b : Idx F) := Formula.forallFreeTop (σ:=language) Kind.raw
  ((lit .here (up a)).imp (lit .here (up b)))

private theorem literalInclusion : D Third.scope (sends (up W) Third.Y) 800 := by
  have raw : D inside witness 0 := (Deduction.hyp .here).enlarge (by decide) le_rfl
  have s : D Early.scope (sectionAt W w) 100 := by
    have t : Deduction Early.scope second 0 0 := .hyp .here
    exact t.right.enlarge (by decide +kernel) (by decide)
  have a := (s.lift .raw).weaken Third.law
  rw [Compose.weaken,rSection] at a
  have b := (a.lift .raw).weaken witness
  rw [Compose.weaken,rSection] at b
  have c := (Third.sectionY.lift .raw).weaken witness
  rw [Compose.weaken,rSection] at c
  have t := putHigher (Stored.grow b) (c.enlarge (by decide) (by decide))
    (Stored.grow raw) rise
  exact t.intro.allI.enlarge (of_decide_eq_true rfl) (by decide)

private theorem liftSends (a₀ : D Γ (sends a b) d) :
    D (liftHyps .raw Γ) (sends (up a) (up b)) (d+1) := by
  have t := a₀.lift .raw
  rw [sends,weaken_forall] at t
  exact t

/-- Keep the same representative and the same equivalence in both sections. -/
private theorem through (law : D Γ (sends a b) 900) (old : D Γ (mem x a) d) :
    D Γ (mem x b) (max d 1000+10) := by
  rw [memOpen] at old
  let P := pick x a
  let Δ := P :: liftHyps .raw Γ
  have row : D Δ P 0 := (Deduction.hyp .here).enlarge (by decide) le_rfl
  obtain ⟨raw,eq⟩ := Stored.splitBoth row ((pickRank ..).trans (by decide))
  have t := (liftSends law).weaken P
  unfold sends at t
  have send : D Δ ((lit .here (up a)).imp (lit .here (up b))) 903 :=
    (t.allE top).enlarge (of_decide_eq_true rfl) le_rfl
  have h : D Δ ((mem x b).weakenFree Kind.raw) 1000 := by
    rw [Quot.moveMem]
    have v : D Δ (lit .here (up b)) 997 := (send.mp raw).enlarge (of_decide_eq_true rfl) (by decide)
    exact Stored.putMember v (Stored.grow eq)
  apply (old.exE (b:=P) (q:=mem x b) h).enlarge _ (by omega)
  have i := memRank x b
  have j : formulaRank P ≤ 18 := pickRank _ _
  unfold K; omega

open Order.Compose (sub)
open private Stored.readAll Stored.readImp from Q5Bounds.Q5.Lower.Frontend.ForcingGraphFunction

theorem belowImage : D scope
    (ambient (sub 0 1) (two (nm (arrive W)) (nm target))) 2000 := by
  have a := (liftSends literalInclusion).weaken (ranked (up L))
  have b := (liftSends a).weaken (ranked (up Third.Y))
  let P := mem (.here : Idx (.raw :: frame)) (up (arrive W))
  let Δ := P :: guard top :: liftHyps .raw scope
  have h : D Δ P 0 := (Deduction.hyp .here).enlarge (by decide) le_rfl
  have z := through (Stored.grow (((liftSends b).weaken (guard top)).weaken P)) h
  rw [show two (nm (arrive W)) (nm target) = nm ∘ two (arrive W) target
      from (SetArithmetic.two_map ..).symm, sub, Stored.readAll, Stored.readImp,
      Stored.readMember, Stored.readMember]
  apply z.intro.intro.allI.enlarge _ (by decide)
  have i := memRank (.here : Idx (.raw :: frame)) (up (arrive W))
  have j := memRank (.here : Idx (.raw :: frame)) (up (up (up Third.Y)))
  simp only [P,formulaRank,guardRank,K]; omega

private theorem toImage : D Third.scope (mem (up L) Third.Y) (2^253+1300) :=
  Stored.grow (through (Stored.grow literalInclusion) beforeRanks)

theorem levelMember : D scope (mem (arrive L) target) (ceiling-2000) := by
  have a := (toImage.lift .raw).weaken (ranked (up L))
  rw [Quot.moveMem] at a
  have b := (a.lift .raw).weaken (ranked (up Third.Y))
  rw [Quot.moveMem] at b
  exact Stored.grow b

theorem levelMemberAt : D scope (mem (arrive L) target) ceiling :=
  Stored.grow levelMember

end Index
end Q5Bounds.Frontend.SetProof.GraphCollect.Assemble.Gap.Early
end

