import Q5Bounds.Q5.Lower.Frontend.ForcingGraphCollectBoth

/-! # Simultaneous collection with a class parameter

Allocate the unary class, then the binary class, then the issued owner.
Eliminate both class parameters, retaining the key supplied at input. -/
noncomputable section
namespace Q5Bounds.Frontend.SetProof.GraphCollect
open Q5Bounds.Q5 Q5Bounds.Q5.Lower
open LaverWA0 YesMetaZFC.Logic YesMetaZFC.Logic.FirstOrder
open CutoffCompactness ScopeCalculus MoveLive
open Source (Deduction)
open Source.Forcing.Realize.Critical
open CodeInduction CodeInduction.Quot
open RawAccessibleNames (guard)
open Proof
open RawUnion (Idx lower)
open Graph (C up edgeRank litRank)
open Compose (atRaw rConj rIff rImp)
open Merge (liftC)
open GraphKit (ambient depth)
open ForcedFinish.Link.Accept.Natural (ambientCost)
open VonNeumannArithmetic (ordered)
open SetArithmetic (three)
variable {F : Ctx} {Γ : Assumptions F} {G : Ctx} {k d : Nat}
  {x y p a b : Idx F} {g c l : C F}
open private Q5Bounds.Frontend.Sets.rename_exists from Q5Bounds.Frontend.Sets
open private fwd raiseRef from Q5Bounds.Q5.Lower.Frontend.CodeCoordOrder

open RawCollect (packet lowerRank guardRank Inputs issueAt issue packetRank)
open private RawCollect.classify RawCollect.refUp from Q5Bounds.Q5.Lower.Frontend.CodeUnionLiteral

def claim (g : C F) (a : Idx F) : Form (.raw :: F) :=
  (guard top).conj ((safe (up g) (up a) .here).conj (complete (up g) (up a) .here))

def promise (g : C F) (a : Idx F) : Form F :=
  (claim g a).existsFreeTop Kind.raw

theorem claimRank (g : C F) (a : Idx F) : formulaRank (claim g a) ≤ 384 := by
  rw [claim,formulaRank,formulaRank,guardRank]
  exact max_le (by decide) (max_le ((safeRank ..).trans (by decide)) (completeRank ..))

theorem promiseRank (g : C F) (a : Idx F) : formulaRank (promise g a) ≤ 384 := by
  rw [promise,formulaRank_ex]
  exact max_le (by decide) (claimRank ..)

theorem rPromise (ρ : VariableRenaming F G) (g : C F) (a : Idx F) :
    (promise g a).renameFree ρ = promise (ρ g) (ρ a) := by
  simp only [promise,Q5Bounds.Frontend.Sets.rename_exists,claim,rConj,rSafe,rComplete]
  rfl

private theorem pairOwner {p q : Form F} {k l : Nat}
    (r : formulaRank p ≤ 384) (s : formulaRank q ≤ 384) (kl : k+1 ≤ l)
    (x : Deduction Γ p 512 k) (y : Deduction Γ q 6000 l) :
    Deduction Γ (p.conj q) 6000 (l+1) := by
  apply (x.andI y).enlarge _ (by omega)
  simp only [formulaRank]
  omega

private def rawEx (u : Form (.raw :: F)) : Form F := u.existsFreeTop Kind.raw

private theorem issueOwner {Δ : Assumptions (.raw :: F)}
    {u : Form (.raw :: F)} (p : Deduction Δ u 6000 1613) (k : formulaRank u ≤ 384) :
    Deduction Δ ((rawEx u).weakenFree Kind.raw) 6000 1614 := by
  obtain ⟨r,rr,rh⟩ := p
  refine ⟨r.exIHere,?_,?_⟩
  · erw [rank_exIHere]; simp only [sortRank]; omega
  · erw [height_exIHere]; omega

private theorem realize (h : Inputs Γ d) (e : d ≤ 14)
    (i : Ref Γ (marks g a l)) (v : Ref Γ (law g c)) :
    Deduction Γ (promise g a) 6000 1620 := by
  let q := packet (up a) (up l) (up c) (.here : Idx (.raw :: F))
  let Δ := q :: liftHyps .raw Γ
  have j := h.push .raw q
  have o : RawUnion.OrderTests Δ 127 :=
    ⟨j.order.down.enlarge le_rfl (by omega),j.order.trans.enlarge le_rfl (by omega)⟩
  have m : Ref Δ (marks (up g) (up a) (up l)) := .there (raiseMarks i)
  have w : Ref Δ (law (up g) (up c)) := .there (raise v)
  have f : Ref Δ (packet (up a) (up l) (up c) .here) := .here
  have u := completeAt f m w o (j.pairs.enlarge le_rfl (by omega))
  have a₁ := safeRank (up g) (up a) .here
  have a₂ := completeRank (up g) (up a) .here
  have y := pairOwner (a₁.trans (by decide)) a₂ (by decide : 10+1 ≤ 1611) (safeAt f m) u
  have pairDepth : formulaRank ((safe (up g) (up a) .here).conj (complete (up g) (up a) .here)) ≤ 384 :=
    max_le (a₁.trans (by decide)) a₂
  have p : Deduction Δ (claim g a) 6000 1613 :=
    pairOwner (by rw [guardRank]; decide) pairDepth (by decide : 36+1 ≤ 1612) (guardOwner f m) y
  have z : Deduction Δ ((promise g a).weakenFree Kind.raw) 6000 1614 :=
    issueOwner p (claimRank g a)
  have t := issueAt h.issue a l c
  unfold issue at t
  apply (t.exE (q:=promise g a) z).enlarge _ (by omega)
  have r := promiseRank g a
  have b : formulaRank q ≤ 100 := packetRank ..
  change max 5961 (max 6000 (max (formulaRank q) (formulaRank (promise g a)+1)+4)) ≤ _
  exact max_le (by decide) (max_le le_rfl ((Nat.add_le_add_right
    (max_le_max b (Nat.add_le_add_right r 1)) 4).trans (by decide)))

private theorem withMarks (h : Inputs Γ d) (e : d ≤ 12)
    (small : F.length ≤ 20) (short : Γ.length ≤ 20) (i : Ref Γ (marks g a l)) :
    Deduction Γ (promise g a) 6000 1624 := by
  refine withRelation g small short (by decide) (promiseRank ..) ?_
  rw [Compose.weaken,rPromise]
  have j := h.push .cls (law (liftC g) .here)
  have u := RawCollect.refUp i .cls
  rw [Compose.weaken,rMarks] at u
  exact realize j (by omega) (.there u) (c:=.here) .here

theorem collect (h : Inputs Γ d) (e : d ≤ 10)
    (small : F.length ≤ 19) (short : Γ.length ≤ 19)
    (g : C F) (a : Idx F) : Deduction Γ (promise g a) 6000 1628 := by
  refine RawCollect.classify (A:=selectPair (up g) (up a) .here)
    (small.trans (by decide)) (short.trans (by decide))
    (by decide) (promiseRank ..) ((selectRank ..).trans (by decide)) ?_
  rw [Compose.weaken,rPromise,marksAtClass]
  exact withMarks (h.push .cls (marks (liftC g) (liftC a) .here)) (by omega)
    (by rw [List.length_cons]; omega)
    (by simp only [List.length_cons,liftHyps,List.length_map]; omega) (l:=.here) .here

end Q5Bounds.Frontend.SetProof.GraphCollect
end
