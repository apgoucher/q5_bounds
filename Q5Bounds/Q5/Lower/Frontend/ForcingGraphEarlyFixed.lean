import Q5Bounds.Q5.Lower.Frontend.ForcingGraphEarly

/-! # Fixed points of the collected graph
A literal representative in the first section has a diagonal graph edge.
Packaging the same representative at both ends yields the diagonal entry
at any equal name, including a name outside the section's raw cutoff. -/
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
open private Stored.guardedForall Stored.readAll Stored.fresh Stored.readImp
  from Q5Bounds.Q5.Lower.Frontend.ForcingGraphFunction

open Compose (rConj rIff)
open private Local.Owner.renameGuard from Q5Bounds.Q5.Lower.Frontend.CodeOwnerNames

open Stored
open Compose (atRaw rImp)
open private Stored.grow from Q5Bounds.Q5.Lower.Frontend.ForcingGraphEdgeBackRow
open private Stored.downLiteral from Q5Bounds.Q5.Lower.Frontend.ForcingGraphDown
open private fwd from Q5Bounds.Q5.Lower.Frontend.CodeCoordOrder
variable {g : C F} {b u z x y : Idx F}

def fixes (g : C F) (c : Idx F) :=
  Formula.forallFreeTop (σ:=language) Kind.raw ((lower .here (up c)).imp
    (ScopeCalculus.edge (.fvar (up g)) (nm .here) (nm .here)))

private theorem readFixed (h : Lowering Γ g a b d) (hd : d ≤ 60)
    (fx : D Γ (fixes g c) 500) (law : D Γ (sectionAt u c) 500)
    (m : D Γ (lit u a) 500) (i : D Γ (lit t u) 500)
    (hx : H Γ x 500) (eq : D Γ (ep x t) 500) : D Γ (J b x x) 50110 := by
  have inside := Stored.downLiteral h hd (Stored.grow m) (Stored.grow i)
  have gate : D Γ ((lit t u).iff ((lower t c).conj (guard (nm t)))) 505 := by
    unfold sectionAt at law
    have j := law.allE (nm t)
    rw [atRaw,rIff,rConj] at j
    exact j.enlarge (of_decide_eq_true rfl) (by decide)
  have small : D Γ (lower t c) 520 := by
    apply ((fwd gate |>.mp i).left).enlarge _ (by decide)
    simp only [formulaRank,Reflect.lowerRank,guardRank,Graph.litRank,K]; omega
  have edge : D Γ (ScopeCalculus.edge (.fvar g) (nm t) (nm t)) 540 := by
    unfold fixes at fx
    have j := fx.allE (nm t)
    rw [atRaw,rImp] at j
    exact (j.mp small).enlarge (of_decide_eq_true rfl) (by decide)
  have ht : H Γ t 540 := by
    apply ((fwd gate |>.mp i).right).enlarge _ (by decide)
    simp only [formulaRank,Reflect.lowerRank,guardRank,Graph.litRank,K]; omega
  have record : D Γ (Stored.raw g a x x t t) 30200 := by
    apply (inside.andI (edge.andI (ht.andI (eq.andI eq)))).enlarge _ (by decide)
    have j := epRank x t
    have f : formulaRank (ScopeCalculus.edge (.fvar g) (nm t) (nm t)) = 0 := rfl
    simp only [formulaRank,Graph.litRank,guardRank,f,K]; omega
  have read := Stored.specialise (d:=50100) (Stored.grow h.lawProof (by omega))
    (Stored.grow hx) (Stored.grow hx)
  apply (read.backward.mp (Stored.pack record)).enlarge _ (by decide)
  have j := rankJ b x x
  have o := rankStored g a x x
  simp only [formulaRank,K]; omega

private theorem fromMember (h : Lowering Γ g a b d) (hd : d ≤ 54)
    (fx : D Γ (fixes g c) 400) (law : D Γ (sectionAt u c) 400)
    (m : D Γ (lit u a) 400) (live : H Γ x 0) (i : D Γ (mem x u) 0) :
    D Γ (J b x x) 50200 := by
  rw [memOpen] at i
  let z := Quot.pick x u
  let Δ := z :: liftHyps .raw Γ
  have w : D Δ ((lit .here (up u)).conj (ep (up x) .here)) 0 :=
    (Deduction.hyp .here).enlarge (by decide) le_rfl
  obtain ⟨p,q⟩ := splitBoth w ((pickRank x u).trans (by decide))
  have out : D Δ ((J b x x).weakenFree Kind.raw) 50110 := by
    rw [Compose.weaken,rJ]
    have f := fx.lift .raw
    have l := law.lift .raw
    rw [fixes,weaken_forall] at f
    rw [sectionAt,weaken_forall] at l
    exact readFixed (c:=up c) (u:=up u) (x:=up x) (t:=.here)
      (h.lift.weaken z) (by omega) (Stored.grow (f.weaken _)) (Stored.grow (l.weaken _))
      (Stored.grow ((m.lift .raw).weaken _)) (Stored.grow p)
      (Stored.grow ((live.lift .raw).weaken _)) (Stored.grow q)
  apply (i.exE (b:=z) (q:=J b x x) out).enlarge _ (by decide)
  have r := rankJ b x x
  have e : formulaRank z ≤ 18 := pickRank x u
  unfold K; omega

theorem fixSection (h : Lowering Γ g a b d) (hd : d ≤ 50)
    (fx : D Γ (fixes g c) 300) (law : D Γ (sectionAt u c) 300)
    (m : D Γ (lit u a) 300) : D Γ (fixedLaw b u) 50500 := by
  let p := mem .here (up u)
  have f := fx.lift .raw
  have l := law.lift .raw
  rw [fixes,weaken_forall] at f
  rw [sectionAt,weaken_forall] at l
  have out := fromMember (c:=up c) (u:=up u) (x:=.here)
    ((h.lift.weaken (guard top)).weaken p) (by omega)
    (Stored.grow ((f.weaken _).weaken _)) (Stored.grow ((l.weaken _).weaken _))
    (Stored.grow (((m.lift .raw).weaken _).weaken _))
    ((Deduction.hyp (.there .here)).enlarge (by decide) le_rfl)
    ((Deduction.hyp .here).enlarge (by decide) le_rfl)
  apply out.intro.intro.allI.enlarge _ (by decide)
  have i := memRank (.here : Idx (.raw :: F)) (up u)
  have j := rankJ (up b) .here .here
  simp only [formulaRank,guardRank,K,p]
  omega

end Q5Bounds.Frontend.SetProof.GraphCollect.Assemble.Gap.Early
end
