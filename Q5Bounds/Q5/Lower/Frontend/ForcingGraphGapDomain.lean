import Q5Bounds.Q5.Lower.Frontend.ForcingGraphGapInput

/-! # The collected graph has exactly the required domain
Open a representative of a member for totality. In the converse
direction read the source of the actual row and use its equality
with the argument to put the argument back in the domain. -/
noncomputable section
namespace Q5Bounds.Frontend.SetProof.GraphCollect.Stored
open Q5Bounds.Q5 Q5Bounds.Q5.Lower
open LaverWA0 YesMetaZFC.Logic YesMetaZFC.Logic.FirstOrder
open CutoffCompactness ScopeCalculus MoveLive
open Source (Deduction)
open Source.Forcing.Realize.Critical
open CodeInduction CodeInduction.Quot
open RawAccessibleNames (guard)
open Proof
open RawUnion (Idx)
open Graph (C up litRank)
open Compose (atRaw rConj rIff rImp rEp)
open GraphKit (ambient depth)
open ForcedFinish.Link.Accept.Natural (ambientCost)
open ForcedFinish.Link (both quantified)
open VonNeumannArithmetic (ordered entry)
open SetArithmetic (three)
open Force (K Pf)
variable {F : Ctx} {Γ : Assumptions F} {G : Ctx} {k d e n : Nat}
  {x y z u v w t p a b : Idx F} {g : C F}

open RawCollect (guardRank)
open private fwd from Q5Bounds.Q5.Lower.Frontend.CodeCoordOrder

open private grow rawParts from Q5Bounds.Q5.Lower.Frontend.ForcingGraphEdgeBackRow

open private sourceLive from Q5Bounds.Q5.Lower.Frontend.ForcingGraphFunctionCompare
open private Quot.moveMem from Q5Bounds.Q5.Lower.Frontend.CodeQuotient

open private Quot.pickAt from Q5Bounds.Q5.Lower.Frontend.CodeQuotient
open private guardedForall from Q5Bounds.Q5.Lower.Frontend.ForcingGraphFunction

private theorem putMember (w : Deduction Γ (lit z a) K d) (h : Deduction Γ (ep x z) K d) :
    Deduction Γ (mem x a) K (d+3) := by
  rw [memOpen]
  change Deduction Γ ((pick x a).existsFreeTop Kind.raw) K (d+3)
  have body : Deduction Γ ((pick x a).instantiateFreeTop (nm z)) K (d+2) := by
    rw [Quot.pickAt]
    have r := epRank x z
    have s : formulaRank (lit z a) = 0 := rfl
    exact (w.andI h).enlarge (by simp only [formulaRank,s,K]; omega) (by omega)
  obtain ⟨t,r,u⟩ := body
  refine ⟨.exI (pick x a) (nm z) t,?_,?_⟩
  · rw [rank_exI]
    exact max_le r ((Nat.add_le_add_right (max_le (by decide) (pickRank _ _)) 2).trans (by decide))
  · rw [height_exI]; omega

private theorem totalAt (h : Lowering Γ g a b d) (hd : d ≤ 54)
    (hx : H Γ x 100) (s : D Γ (mem x a) 100) : D Γ (imageOf b x) 50300 := by
  rw [memOpen] at s
  let q := Quot.pick x a
  let Δ := q :: liftHyps .raw Γ
  have w : D Δ ((lit .here (up a)).conj (ep (up x) .here)) 0 :=
    (Deduction.hyp .here).enlarge (by decide) le_rfl
  obtain ⟨i,j⟩ := splitBoth w ((pickRank x a).trans (by decide))
  have p : D Δ ((imageOf b x).weakenFree Kind.raw) 50200 := by
    rw [Compose.weaken,rImage]
    exact literalImage (z:=up x) (t:=.here) (h.lift.weaken q) (by omega)
      (grow ((hx.lift .raw).weaken q)) (grow i) (grow j)
  apply (s.exE (b:=q) (q:=imageOf b x) p).enlarge _ (by decide)
  have r := imageRank b x
  have e : formulaRank q ≤ 18 := pickRank x a
  unfold K; omega

private theorem contains (s : D Γ (stored g a x y) 50050) : D Γ (mem x a) 50058 := by
  refine useRow (P:=mem x a) (e:=31000) s ((memRank ..).trans (by decide)) ?_
  have row : D (rowScope Γ g a x y)
      (raw (up (up g)) (twice a) (twice x) (twice y) (xSlot F) .here) 0 :=
    (Deduction.hyp .here).enlarge (by decide) le_rfl
  have lt := (splitBoth row ((rankRaw ..).trans (by decide))).1
  have eq := (rawParts (grow row)).2.2.1
  rw [Quot.moveMem,Quot.moveMem]
  exact grow (putMember (grow lt) eq)

private theorem coveredAt (h : Lowering Γ g a b d) (hd : d ≤ 10)
    (hx : H Γ x 0) (m : D Γ (imageOf b x) 100) : D Γ (mem x a) 50500 := by
  let q := J (up b) (up x) .here
  let Δ := q :: guard top :: liftHyps .raw Γ
  have u := (h.lift.weaken (guard top)).weaken q
  have i : H Δ (up x) 100 := grow (((hx.lift .raw).weaken _).weaken _)
  have j : H Δ .here 100 := (Deduction.hyp (.there .here)).enlarge (by decide) (by decide)
  have t := toStored (grow u.lawProof (by omega)) i j
    ((Deduction.hyp .here).enlarge (by decide) (by decide))
  have v : D Δ ((mem x a).weakenFree Kind.raw) 50058 := by
    rw [Quot.moveMem]
    exact contains t
  have e : formulaRank q ≤ 150 := rankJ ..
  apply (ForcedFinish.Link.useBlock 1 q (mem x a) (Γ:=Γ) (k:=K)
    (by decide) ((Nat.add_le_add_right (Nat.add_le_add_right e 20) 8).trans (by decide))
    ((Nat.add_le_add_right (memRank ..) 20).trans (by decide)) m v).enlarge le_rfl (by decide)

open Assemble.Gap (totalLaw coveredLaw)

private theorem totalIn (h : Lowering Γ g a b 0) : D Γ (totalLaw b a) 51000 := by
  let p := mem .here (up a)
  have t := (h.lift.weaken (guard top)).weaken p
  have h := totalAt (x:=.here) t (by decide)
    ((Deduction.hyp (.there .here)).enlarge (by decide) (by decide))
    ((Deduction.hyp .here).enlarge (by decide) (by decide))
  apply h.intro.intro.allI.enlarge _ (by decide)
  have i := memRank (.here : Idx (.raw :: F)) (up a)
  have j := imageRank (up b) .here
  simp only [formulaRank,guardRank,K,p]
  omega

private theorem coveredIn (h : Lowering Γ g a b 0) : D Γ (coveredLaw b a) 51000 := by
  let p := imageOf (up b) .here
  have t := (h.lift.weaken (guard top)).weaken p
  have h := coveredAt (x:=.here) t (by decide)
    ((Deduction.hyp (.there .here)).enlarge (by decide) le_rfl)
    ((Deduction.hyp .here).enlarge (by decide) (by decide))
  apply h.intro.intro.allI.enlarge _ (by decide)
  have i := memRank (.here : Idx (.raw :: F)) (up a)
  have j := imageRank (up b) .here
  simp only [formulaRank,guardRank,K,p]
  omega

theorem domainAll : D opened (totalLaw .here (up .here)) 51000 := totalIn loweringOpened
theorem domainOnly : D opened (coveredLaw .here (up .here)) 51000 := coveredIn loweringOpened

end Q5Bounds.Frontend.SetProof.GraphCollect.Stored
end
