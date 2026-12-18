import Q5Bounds.Q5.Lower.Frontend.CodeUnionBound

/-! # One guarded set bounds all literal witnesses -/
noncomputable section
namespace Q5Bounds.Frontend.SetProof.RawCollect
open Q5Bounds.Q5.Lower
open LaverWA0 YesMetaZFC.Logic YesMetaZFC.Logic.FirstOrder
open CutoffCompactness ScopeCalculus MoveLive
open Source (Deduction)
open Source.Forcing.Realize.Critical
open CodeInduction CodeInduction.Quot
open RawAccessibleNames (guard)
open Proof
open RawUnion (Idx lower)
open Graph (C up coded edgeRank codedRank)
open Compose (atRaw rCoord rEdge rConj rIff rImp)
open Merge (liftC)
open Force (K Pf)
open GraphKit (ambient depth)
open ForcedFinish.Link (quantified both)
open ForcedFinish.Link.Accept.Natural (ambientCost shift)
variable {F : Ctx} {Γ : Assumptions F} {G : Ctx} {k d n : Nat}
  {x y z a b t w u v : Idx F} {c l : C F}
  {P : HF.Formula (n+2)} {σ : Fin n → Idx F}

open private Q5Bounds.Frontend.Sets.rename_exists from Q5Bounds.Frontend.Sets

theorem rFound (ρ : VariableRenaming F G) (P : HF.Formula (n+2))
    (σ : Fin n → Idx F) (x : Idx F) :
    (found P σ x).renameFree ρ = found P (fun i => ρ (σ i)) (ρ x) := by
  rw [found,Q5Bounds.Frontend.Sets.rename_exists,rRel]; rfl

theorem rInside (ρ : VariableRenaming F G) (P : HF.Formula (n+2))
    (σ : Fin n → Idx F) (x b : Idx F) :
    (inside P σ x b).renameFree ρ = inside P (fun i => ρ (σ i)) (ρ x) (ρ b) := by
  rw [inside,Q5Bounds.Frontend.Sets.rename_exists,rConj,rRel]; rfl

theorem rProp (ρ : VariableRenaming F G) (P : HF.Formula (n+2))
    (σ : Fin n → Idx F) (x a b : Idx F) :
    (propertyAt P σ x a b).renameFree ρ =
    propertyAt P (fun i => ρ (σ i)) (ρ x) (ρ a) (ρ b) := by
  rw [propertyAt,rImp,rImp,rFound,rInside]; rfl

theorem rOwner (ρ : VariableRenaming F G) (P : HF.Formula (n+2))
    (σ : Fin n → Idx F) (a b : Idx F) :
    (owner P σ a b).renameFree ρ = owner P (fun i => ρ (σ i)) (ρ a) (ρ b) := by
  rw [owner,rename_forall,rProp]; rfl

def claim (P : HF.Formula (n+2)) (σ : Fin n → Idx F) (a : Idx F) : Form (.raw :: F) :=
  (guard top).conj (owner P (up ∘ σ) (up a) .here)

def promise (P : HF.Formula (n+2)) (σ : Fin n → Idx F) (a : Idx F) : Form F :=
  (claim P σ a).existsFreeTop Kind.raw

theorem rPromise (ρ : VariableRenaming F G) (P : HF.Formula (n+2))
    (σ : Fin n → Idx F) (a : Idx F) :
    (promise P σ a).renameFree ρ = promise P (fun i => ρ (σ i)) (ρ a) := by
  rw [promise,Q5Bounds.Frontend.Sets.rename_exists,claim,rConj,rOwner]; rfl

theorem claimRank (p : depth P ≤ 90) (σ : Fin n → Idx F) (a : Idx F) :
    formulaRank (claim P σ a) ≤ 384 := by
  rw [claim,formulaRank,guardRank]
  exact max_le (by decide) (ownerRank p ..)

theorem promiseRank (p : depth P ≤ 90) (σ : Fin n → Idx F) (a : Idx F) :
    formulaRank (promise P σ a) ≤ 384 := by
  rw [promise,formulaRank_ex]
  exact max_le (by decide) (claimRank p ..)

/-- The four tests and quotient laws brought into an open parameter context. -/
structure Inputs (Γ : Assumptions F) (d : Nat) : Prop where
  issue : Issuing Γ (131+d)
  pairs : Merge.pairs Γ (108+d)
  order : RawUnion.OrderTests Γ (108+d)
  laws : RawSeparate.Laws Γ (14140+d)

theorem inputs : Inputs context 0 :=
  ⟨startIssuing, Quot.Input.pairsAtContext, RawUnion.tests, RawSeparate.startLaws⟩

theorem Inputs.push (h : Inputs Γ d) (s : Kind) (q : Form (s :: F)) :
    Inputs (q :: liftHyps s Γ) (d+2) := by
  have j : RawUnion.OrderTests (liftHyps s Γ) (108+d+1) :=
    ⟨h.order.down.lift s,h.order.trans.lift s⟩
  exact ⟨(liftIssue h.issue s).weaken _,(Merge.liftPairs s h.pairs).weaken _,
    j.weaken _,(h.laws.lift s).weaken _⟩

theorem Inputs.add (h : Inputs Γ d) : Inputs (Quot.Input.add Γ) (d+2) :=
  h.push .raw _

private def refUp {q : Form F} (i : Ref Γ q) (s : Kind) :
    Ref (liftHyps s Γ) (q.weakenFree s) := by
  induction i with
  | here => exact .here
  | there _ ih => exact .there ih

private theorem realize (p : depth P ≤ 90) (h : Inputs Γ d) (e : d ≤ 14)
    (a : Idx F) (i : Ref Γ (marks l)) (g : Ref Γ (law P σ c)) :
    Deduction Γ (promise P σ a) 6000 1620 := by
  let q := packet (up a) (up l) (up c) (.here : Idx (.raw :: F))
  let Δ := q :: liftHyps .raw Γ
  have j := h.push .raw q
  have o : RawUnion.OrderTests Δ 127 :=
    ⟨j.order.down.enlarge le_rfl (by omega),j.order.trans.enlarge le_rfl (by omega)⟩
  have m : Ref Δ (marks (up l)) := .there (refUp i .raw)
  have w : Ref Δ (law P (up ∘ σ) (up c)) := .there (raise g)
  have f : Ref Δ (packet (up a) (up l) (up c) .here) := .here
  have u := boundAt p f m w o (j.pairs.enlarge le_rfl (by omega))
  have v : Deduction Δ (claim P σ a) 6000 1612 := by
    apply ((guardOwner f m).andI u).enlarge _ le_rfl
    have k := ownerRank p (up ∘ σ) (up a) .here
    simp only [formulaRank,guardRank]; omega
  obtain ⟨r,rr,rh⟩ := v
  have k := claimRank p σ a
  have y : Deduction Δ ((promise P σ a).weakenFree Kind.raw) 6000 1613 := by
    refine ⟨r.exIHere,?_,?_⟩
    · erw [rank_exIHere]; simp only [sortRank]; omega
    · erw [height_exIHere]; omega
  have t := issueAt h.issue a l c
  unfold issue at t
  apply (t.exE (q:=promise P σ a) y).enlarge _ (by omega)
  have r := promiseRank p σ a
  have b : formulaRank q ≤ 100 := packetRank ..
  change max 5961 (max 6000 (max (formulaRank q) (formulaRank (promise P σ a)+1)+4)) ≤ _
  omega

private theorem classify {Q : Form F} {A : Form (.raw :: F)}
    (small : F.length ≤ 20) (short : Γ.length ≤ 20) (w : 100 ≤ d)
    (qr : formulaRank Q ≤ 384) (ar : formulaRank A ≤ 384)
    (h : Deduction (classLaw A :: liftHyps .cls Γ) (Q.weakenFree Kind.cls) 6000 d) :
    Deduction Γ Q 6000 (d+4) := by
  obtain ⟨u,ur,uh⟩ := h
  refine ⟨Proof.classCase A u,?_,?_⟩
  · apply (rank_classCase u).trans
    omega
  · rw [height_classCase]; omega

private theorem withMarks (p : depth P ≤ 90) (h : Inputs Γ d) (e : d ≤ 12)
    (small : F.length ≤ 20) (short : Γ.length ≤ 20)
    (σ : Fin n → Idx F) (a : Idx F) (i : Ref Γ (marks l)) :
    Deduction Γ (promise P σ a) 6000 1624 := by
  refine classify (A:=predicate P σ) small short (by decide) (promiseRank p ..) (blockRank p ..) ?_
  rw [Compose.weaken,rPromise,lawAtClass]
  have j := h.push .cls (law P (liftC ∘ σ) .here)
  have u : Ref (liftHyps .cls Γ) (marks (liftC l)) := refUp i .cls
  exact realize p j (by omega) (liftC a) (.there u) (c:=.here) .here

theorem literal (p : depth P ≤ 90) (h : Inputs Γ d) (e : d ≤ 10)
    (small : F.length ≤ 19) (short : Γ.length ≤ 19)
    (σ : Fin n → Idx F) (a : Idx F) : Deduction Γ (promise P σ a) 6000 1628 := by
  refine classify (A:=guard top) (small.trans (by decide)) (short.trans (by decide))
    (by decide) (promiseRank p ..) (by rw [guardRank]; decide) ?_
  rw [Compose.weaken,rPromise]
  exact withMarks p (h.push .cls (marks .here)) (by omega)
    (by rw [List.length_cons]; omega)
    (by simp only [List.length_cons,liftHyps,List.length_map]; omega)
    (liftC ∘ σ) (liftC a) (l:=.here) .here

end Q5Bounds.Frontend.SetProof.RawCollect
end
