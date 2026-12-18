import Q5Bounds.Q5.Lower.Frontend.CodeUnionCollectionFormula

/-! # Reading a bounded witness on a changed representative -/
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

theorem literalMember (h : Inputs Γ d) (e : d ≤ 30)
    (small : F.length ≤ 20) (short : Γ.length ≤ 20)
    (m : Deduction Γ (lit x a) 512 1) :
    Deduction Γ (mem x a) K 14003 := by
  have r := Diagonal.reflexive x (small.trans (by decide)) (short.trans (by decide))
    (h.pairs.enlarge le_rfl (by omega))
  exact (Quot.put (x:=x) (z:=x) (m.enlarge (by decide) (by decide)) r).enlarge
    (by decide) le_rfl

theorem takeInside (p : depth P ≤ 90) (h : Inputs Γ d) (e : d ≤ 28)
    (small : F.length ≤ 19) (short : Γ.length ≤ 19)
    (r : Deduction Γ (inside P σ x b) K 14100) :
    Deduction Γ (answer P σ x b) K 14101 := by
  let q := (lit .here (up b)).conj (relation P (up ∘ σ) (up x) .here)
  let Δ := q :: liftHyps .raw Γ
  have w : Deduction Δ q 0 0 := .hyp .here
  have u := relRank p (up ∘ σ) (up x) .here
  have v := readRank p (up ∘ σ) (up x) .here
  have j := memRank .here (up b)
  have t : Deduction Δ (lit .here (up b)) 512 1 := by
    apply w.left.enlarge _ le_rfl
    simp only [formulaRank,Graph.litRank]; omega
  have m := literalMember (h.push .raw q) (by omega)
    (by rw [List.length_cons]; omega)
    (by simp only [q,liftHyps,List.length_cons,List.length_map]; omega) t
  have g : Deduction Δ (guard top) K 14007 := by
    apply w.right.left.enlarge _ (by decide)
    simp only [K,relation,formulaRank,Graph.litRank,guardRank]; omega
  have a : Deduction Δ (readAt P (up ∘ σ) (up x) .here) K 14003 := by
    apply w.right.right.enlarge _ (by decide)
    simp only [K,relation,formulaRank,Graph.litRank,guardRank]; omega
  have y := RawSeparate.bothI (j.trans (by decide)) (v.trans (by decide)) m a
  have z : Deduction Δ ((answer P σ x b).weakenFree Kind.raw) K 14011 := by
    apply RawSeparate.fresh _ g y
    simp only [both,formulaRank]; omega
  unfold inside at r
  apply (r.exE (q:=answer P σ x b) z).enlarge _ (by decide)
  have k := answerRank p σ x b
  simp only [K,formulaRank,Graph.litRank]; omega

private theorem totalAt (p : depth P ≤ 90) (x : Idx F)
    (t : Deduction Γ (total P σ a) K 100) :
    Deduction Γ ((guard (nm x)).imp ((mem x a).imp (need P σ x))) K 101 := by
  unfold total at t
  have w := t.allE (nm x)
  rw [atRaw,rImp,rImp,rMem,rNeed] at w
  apply w.enlarge _ le_rfl
  have v := needRank p (up ∘ σ) .here
  have m := memRank .here (up a)
  simp only [K,formulaRank,guardRank]; omega

private theorem ownerAt (p : depth P ≤ 90) (x : Idx F)
    (o : Deduction Γ (owner P σ a b) K 100) :
    Deduction Γ (propertyAt P σ x a b) K 101 := by
  unfold owner at o
  have w := o.allE (nm x)
  rw [atRaw,rProp] at w
  apply w.enlarge _ le_rfl
  have v := propRank p (up ∘ σ) .here (up a) (up b)
  unfold K; omega

theorem representative (p : depth P ≤ 90) (h : Inputs Γ d) (e : d ≤ 28)
    (small : F.length ≤ 19) (short : Γ.length ≤ 19)
    (g : Ref Γ (guard (nm a))) (i : Ref Γ (guard (nm z)))
    (l : RawSeparate.Live Γ (Fin.cases b σ))
    (q : Ref Γ ((lit x a).conj (ep z x)))
    (o : Deduction Γ (owner P σ a b) K 100)
    (t : Deduction Γ (total P σ a) K 100) :
    Deduction Γ (answer P σ z b) K 16275 := by
  have m := RawUnion.litOfPick q
  have y := RawUnion.childGuard (small.trans (by decide)) (short.trans (by decide))
    ((Deduction.hyp g).enlarge (by decide) le_rfl) m
  have r := literalMember h (by omega) (small.trans (by decide)) (short.trans (by decide))
    (m.enlarge (by decide) le_rfl)
  have f := (unpack p σ x).mp (((totalAt p x t).mp y).mp r)
  have u := (ownerAt p x o).mp m |>.mp f
  have v := takeInside p h e small short (u.enlarge (by decide) (by decide))
  have s := RawSeparate.supply h.laws (by omega) (Fin.cases b σ) l
    ((Deduction.hyp i).enlarge (by decide) (by decide))
    (y.enlarge (by decide) (by decide)) (RawUnion.eqOfPick q)
  have k := (RawSeparate.agreement (boundedEx P) (exDepth p) s).2
  rw [answerEq,answerEq] at k
  exact k.mp v

end Q5Bounds.Frontend.SetProof.RawCollect
end
