import Q5Bounds.Q5.Lower.Frontend.ForcingGraphEarlyArrow
import Q5Bounds.Q5.Lower.Frontend.ForcingGraphEarlyBirth
import Q5Bounds.Q5.Lower.Frontend.ForcingGraphLevels

/-! # A representative for the second image of the critical level
Reflect the law of the section at q below r, then identify the chosen
owner with the image of L by transport along p → q. -/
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

open private birth keep from Q5Bounds.Q5.Lower.Frontend.ForcingGraphEarlyBirth
open private hereditaryOwner from Q5Bounds.Q5.Lower.Frontend.ForcingGraphEarlyLive
open private link from Q5Bounds.Q5.Lower.Frontend.ForcingGraphEarlyArrow
open Compose (atRaw rIff rConj)

namespace Third

abbrev Y : Idx (.raw :: env) := .here
abbrev law := located Y (up q) (up r)
abbrev scope := law :: liftHyps .raw Early.scope

theorem existsY : D Early.scope (law.existsFreeTop Kind.raw) 200 := by
  have qr := Local.highBoundary.enlarge le_rfl (by decide : 114 ≤ 116)
  exact (keep (v:=second) (keep (v:=first) (keep (v:=roster classKey .here)
    (keep (v:=Local.GraphDomain.packet) (birth initialQ qr))))).enlarge le_rfl (by decide)

theorem live : H scope Y 200 :=
  (hereditaryOwner (Δ:=Early.scope) (up q) (up r)).enlarge (by decide) (by decide)

private theorem given : Deduction scope law 0 0 := .hyp .here

theorem sectionY : Deduction scope (sectionAt Y (up q)) 16000 200 :=
  given.right.enlarge (by decide +kernel) (by decide)

theorem literal : D scope (lit Y (up R)) 300 := by
  have i := (levelR.lift .raw).weaken law
  rw [Compose.weaken,rSection] at i
  unfold sectionAt at i
  have j := i.allE (nm Y)
  rw [atRaw,rIff,rConj] at j
  have b : Deduction scope
      ((lit Y (up R)).iff ((lower Y (up r)).conj (guard top))) 16000 203 :=
    j.enlarge (by decide +kernel) le_rfl
  apply (b.backward.mp (given.left.andI live)).enlarge <;> decide +kernel

private theorem source : Deduction scope (sectionAt (up L) (up p)) 16000 96 := by
  have i : Deduction middle first 0 0 := .hyp .here
  have a : Deduction middle (sectionAt .here (up (up (up initialP)))) 16000 10 :=
    i.right.enlarge (by decide +kernel) (by decide)
  have b := (a.lift .raw).weaken second
  rw [Compose.weaken,rSection] at b
  have c := (b.lift .raw).weaken law
  rw [Compose.weaken,rSection] at c
  exact c.enlarge le_rfl (by decide)

private theorem firstEdge :
    Deduction scope (edge (.fvar (up g)) (nm (up p)) (nm (up midPoint))) 5961 176 := by
  have i := (((startEdge.lift .raw).weaken Local.GraphDomain.packet).lift .raw).weaken
    (roster classKey .here)
  have v := ((((i.lift .raw).weaken first).lift .raw).weaken second)
  exact ((v.lift .raw).weaken law).enlarge le_rfl (by decide)

private theorem secondEdge :
    Deduction scope (edge (.fvar (up g)) (nm (up midPoint)) (nm (up q))) 5961 176 := by
  have i := (((Local.nextEdge.lift .raw).weaken Local.GraphDomain.packet).lift .raw).weaken
    (roster classKey .here)
  have v := ((((i.lift .raw).weaken first).lift .raw).weaken second)
  exact ((v.lift .raw).weaken law).enlarge le_rfl (by decide)

private abbrev middleLaw := located .here (up (up midPoint)) (up (up r))
private abbrev bothScope := middleLaw :: liftHyps .raw scope

private theorem existsMiddle : D scope (middleLaw.existsFreeTop Kind.raw) 202 := by
  have qr := imageBelow.enlarge le_rfl (by decide : 113 ≤ 116)
  exact (keep (v:=law) (keep (v:=second) (keep (v:=first) (keep (v:=roster classKey .here)
    (keep (v:=Local.GraphDomain.packet) (birth initialMid qr)))))).enlarge le_rfl (by decide)

private theorem middleLive : H bothScope .here 200 :=
  (hereditaryOwner (Δ:=scope) (up (up midPoint)) (up (up r))).enlarge (by decide) (by decide)

private theorem midGiven : Deduction bothScope middleLaw 0 0 := .hyp .here

private theorem midLiteral : D bothScope (lit .here (up (up R))) 300 := by
  have i := (((levelR.lift .raw).weaken law).lift .raw).weaken middleLaw
  rw [Compose.weaken,Compose.weaken,rSection,rSection] at i
  unfold sectionAt at i
  have j := i.allE top
  rw [atRaw,rIff,rConj] at j
  have b : Deduction bothScope
      ((lit .here (up (up R))).iff ((lower .here (up (up r))).conj (guard top))) 16000 205 :=
    j.enlarge (by decide +kernel) le_rfl
  apply (b.backward.mp (midGiven.left.andI middleLive)).enlarge <;> decide +kernel

open private Stored.grow from Q5Bounds.Q5.Lower.Frontend.ForcingGraphEdgeBackRow

private theorem middleArrows :
    D bothScope (J (up (up E)) (up (up L)) .here) 51000 ∧
    D bothScope (J (up (up E)) .here (up Y)) 51000 := by
  have world := (((World.start.lift.weaken first).lift.weaken second).lift.weaken law).lift.weaken middleLaw
  have pairs := (Merge.liftPairs .raw ((Merge.liftPairs .raw pairProof).weaken law)).weaken middleLaw
  have pairs' := pairs.enlarge le_rfl (by decide : 134 ≤ 135)
  have h := (lowerScope.lift.weaken law).lift.weaken middleLaw
  let ρ : VariableRenaming GraphSetup.names (Kind.raw :: Kind.raw :: env) :=
    fun i => .there (.there (ι i))
  have mid : Deduction bothScope (sectionAt .here (up (up midPoint))) 16000 100 :=
    midGiven.right.enlarge (by decide +kernel) (by decide)
  have x := (source.lift .raw).weaken middleLaw
  rw [Compose.weaken,rSection] at x
  have y : Deduction scope (sectionAt Y (up q)) 16000 190 :=
    given.right.enlarge (by decide +kernel) (by decide)
  have y' := (y.lift .raw).weaken middleLaw
  rw [Compose.weaken,rSection] at y'
  have z : H scope Y 190 :=
    (hereditaryOwner (Δ:=Early.scope) (up q) (up r)).enlarge (by decide) (by decide)
  constructor
  · exact link (ρ:=ρ) (d:=4) h (by decide) world.scope pairs'
      (by decide) (by decide +kernel) (x.enlarge le_rfl (by decide)) (mid.enlarge le_rfl (by decide))
      (((firstEdge.lift .raw).weaken middleLaw).enlarge le_rfl (by decide))
      (Stored.grow ((((liveL.lift .raw).weaken law).lift .raw).weaken middleLaw)) middleLive
      (Stored.grow ((((litL.lift .raw).weaken law).lift .raw).weaken middleLaw))
  · exact link (ρ:=ρ) (d:=4) h (by decide) world.scope pairs'
      (by decide) (by decide +kernel) mid (y'.enlarge le_rfl (by decide))
      (((secondEdge.lift .raw).weaken middleLaw).enlarge le_rfl (by decide))
      (Stored.grow middleLive) (Stored.grow ((z.lift .raw).weaken middleLaw)) (Stored.grow midLiteral)

theorem arrow : D scope (Stored.J2 (up E) (up L) Y) (2^253+500) := by
  have prior := (((Prior.initial.enter first).enter second).enter law).enter middleLaw
  have body : D bothScope ((Stored.J2 (up E) (up L) Y).weakenFree Kind.raw) (2^253+336) := by
    rw [Compose.weaken,Stored.rStep]
    exact Stored.putStep (d:=2^253+300) (Stored.grow prior.graph)
      (Stored.grow ((((liveL.lift .raw).weaken law).lift .raw).weaken middleLaw))
      (Stored.grow middleLive) (Stored.grow ((live.lift .raw).weaken middleLaw))
      (Stored.grow middleArrows.1) (Stored.grow middleArrows.2)
  apply (existsMiddle.exE (b:=middleLaw) (q:=Stored.J2 (up E) (up L) Y) body).enlarge _ (by decide)
  have p := Stored.rankStep (up E) (up L) Y
  have z : formulaRank middleLaw ≤ 4000 := by decide +kernel
  unfold K
  omega

theorem close (ranks : D scope ((twoNames E W R L).weakenFree Kind.raw)
    (2^253+2^250)) : Ranks := by
  apply (existsY.exE (q:=twoNames E W R L) ranks).enlarge _ (by decide)
  have t := priceNames (.here : Idx before) (up .here)
  simp only [fourNames,threeNames,formulaRank_ex,sortRank,Nat.zero_max] at t
  have k : formulaRank law ≤ 4000 := by decide +kernel
  change formulaRank (twoNames E W R L) ≤ 4000 at t
  unfold K; omega

end Third
end Q5Bounds.Frontend.SetProof.GraphCollect.Assemble.Gap.Early
end
