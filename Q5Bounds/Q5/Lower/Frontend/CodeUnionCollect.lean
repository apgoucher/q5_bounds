import Q5Bounds.Q5.Lower.Frontend.CodeUnionQuotient

/-! # From a raw bound to the Collection scheme at guarded parameters -/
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

open private RawCollect.refUp from Q5Bounds.Q5.Lower.Frontend.CodeUnionLiteral

theorem Inputs.weaken (h : Inputs Γ d) (q : Form F) : Inputs (q :: Γ) (d+1) :=
  ⟨h.issue.weaken _,h.pairs.weaken _,h.order.weaken _,h.laws.weaken _⟩

def Guards (Γ : Assumptions F) (σ : Fin n → Idx F) :=
  ∀ i, Ref Γ (guard (nm (σ i)))

private def raised (i : Ref Γ (guard (nm x))) :
    Ref (liftHyps .raw Γ) (guard (nm (up x))) :=
  RawCollect.refUp i .raw

private theorem atMember (p : depth P ≤ 90) (h : Inputs Γ d) (e : d ≤ 24)
    (small : F.length ≤ 18) (short : Γ.length ≤ 17)
    (g : Ref Γ (guard (nm a))) (i : Ref Γ (guard (nm z)))
    (j : Ref Γ (guard (nm b))) (l : Guards Γ σ)
    (o : Deduction Γ (owner P σ a b) K 20)
    (t : Deduction Γ (total P σ a) K 20) :
    Deduction Γ ((mem z a).imp (answer P σ z b)) K 16280 := by
  let m := mem z a
  let q := Quot.pick z a
  let Δ := q :: liftHyps .raw (m :: Γ)
  have u : Deduction Δ (owner P (up ∘ σ) (up a) (up b)) K 100 := by
    have y := ((o.weaken m).lift .raw).weaken q
    rw [Compose.weaken,rOwner] at y
    exact y.enlarge le_rfl (by decide)
  have v : Deduction Δ (total P (up ∘ σ) (up a)) K 100 := by
    have y := ((t.weaken m).lift .raw).weaken q
    rw [Compose.weaken,rTotal] at y
    exact y.enlarge le_rfl (by decide)
  have w : RawSeparate.Live Δ (Fin.cases (up b) (up ∘ σ)) := by
    refine Fin.cases ?_ ?_
    · have r : Ref Δ (guard (nm (up b))) := .there (raised (.there j))
      exact (Deduction.hyp r).enlarge (by decide) le_rfl
    · intro k
      have r : Ref Δ (guard (nm (up (σ k)))) := .there (raised (.there (l k)))
      exact (Deduction.hyp r).enlarge (by decide) le_rfl
  have r := representative p ((h.weaken m).push .raw q) (by omega)
    (by rw [List.length_cons]; omega)
    (by simp only [q,m,liftHyps,List.length_cons,List.length_map]; omega)
    (.there (raised (.there g))) (.there (raised (.there i))) w (x:=.here) .here u v
  have y : Deduction Δ ((answer P σ z b).weakenFree Kind.raw) K 16275 := by
    rw [Compose.weaken,rAnswer]
    exact r
  have a' : Deduction (m :: Γ) (mem z a) 0 0 := .hyp .here
  rw [memOpen] at a'
  apply (a'.exE (q:=answer P σ z b) (b:=Quot.pick z a) y).intro.enlarge _ le_rfl
  have a₀ := pickRank z a
  have a₁ := answerRank p σ z b
  have a₂ := memRank z a
  simp only [m,formulaRank,K]; omega

private theorem boundedAt (p : depth P ≤ 90) (h : Inputs Γ d) (e : d ≤ 22)
    (small : F.length ≤ 17) (short : Γ.length ≤ 16)
    (g : Ref Γ (guard (nm a))) (j : Ref Γ (guard (nm b))) (l : Guards Γ σ)
    (o : Deduction Γ (owner P σ a b) K 10)
    (t : Deduction Γ (total P σ a) K 10) :
    Deduction Γ (bounded P σ a b) K 16282 := by
  have u : Deduction (Quot.Input.add Γ) (owner P (up ∘ σ) (up a) (up b)) K 20 := by
    have y := (o.lift .raw).weaken (guard top)
    rw [Compose.weaken,rOwner] at y
    exact y.enlarge le_rfl (by decide)
  have v : Deduction (Quot.Input.add Γ) (total P (up ∘ σ) (up a)) K 20 := by
    have y := (t.lift .raw).weaken (guard top)
    rw [Compose.weaken,rTotal] at y
    exact y.enlarge le_rfl (by decide)
  have r := atMember p h.add (by omega)
    (by rw [List.length_cons]; omega)
    (by simp only [Quot.Input.add,liftHyps,List.length_cons,List.length_map]; omega)
    (.there (raised g)) (z:=.here) .here (.there (raised j))
    (fun k => .there (raised (l k))) u v
  apply r.intro.allI.enlarge _ le_rfl
  have u := memRank .here (up a)
  have v := answerRank p (fun k => up (σ k)) .here (up b)
  simp only [formulaRank,guardRank,K]; omega

private theorem useClaim (p : depth P ≤ 90) (h : Inputs Γ d) (e : d ≤ 21)
    (small : F.length ≤ 17) (short : Γ.length ≤ 15)
    (g : Ref Γ (guard (nm a))) (l : Guards Γ σ)
    (r : Deduction Γ ((guard (nm b)).conj (owner P σ a b)) 0 0)
    (t : Deduction Γ (total P σ a) K 2) :
    Deduction Γ (bounded P σ a b) K 16284 := by
  have u := ownerRank p σ a b
  have o : Deduction (guard (nm b) :: Γ) (owner P σ a b) K 10 := by
    apply (r.right.weaken _).enlarge _ (by decide)
    simp only [K,formulaRank,guardRank]; omega
  have y := boundedAt p (h.weaken (guard (nm b))) (by omega) small
    (by rw [List.length_cons]; omega) (.there g) .here (fun k => .there (l k))
    o ((t.weaken _).enlarge le_rfl (by decide))
  apply (r.left.cut y).enlarge _ le_rfl
  have v := boundedRank p σ a b
  simp only [K,formulaRank,guardRank]; omega

theorem collect (p : depth P ≤ 90) (h : Inputs Γ d) (e : d ≤ 10)
    (small : F.length ≤ 16) (short : Γ.length ≤ 13)
    (g : Ref Γ (guard (nm a))) (l : Guards Γ σ) :
    Deduction Γ (collection P σ a) K 16293 := by
  let t := total P σ a
  let q := claim P σ a
  let Δ := q :: liftHyps .raw (t :: Γ)
  have f : Deduction (t :: Γ) t K 0 := (Deduction.hyp .here).enlarge (by decide) le_rfl
  have u : Deduction Δ (total P (up ∘ σ) (up a)) K 2 := by
    have x := (f.lift .raw).weaken q
    simp only [Compose.weaken,t,rTotal] at x
    exact x
  have w : Deduction Δ ((guard top).conj (owner P (up ∘ σ) (up a) .here)) 0 0 := .hyp .here
  have v := useClaim p ((h.weaken t).push .raw q) (by omega)
    (by rw [List.length_cons]; omega)
    (by simp only [liftHyps,List.length_cons,List.length_map]; omega)
    (.there (raised (.there g))) (fun i => .there (raised (.there (l i)))) (b:=.here) w u
  have s := boundedRank p (up ∘ σ) (up a) .here
  have z : Deduction Δ (guard top) K 16284 := by
    apply w.left.enlarge _ (by decide)
    have k := ownerRank p (up ∘ σ) (up a) .here
    simp only [K,formulaRank,guardRank]; omega
  have y := RawSeparate.fresh (s.trans (by decide)) z v
  have a₀ := (literal p h e (small.trans (by decide)) (short.trans (by decide)) σ a).weaken t
  unfold promise at a₀
  apply (a₀.exE (q:=quantified (bounded P (up ∘ σ) (up a) .here)) y).intro.enlarge _ le_rfl
  have k := claimRank p σ a
  have r := totalRank p σ a
  simp only [t,K,quantified,formulaRank,formulaRank_all,guardRank]; omega

end Q5Bounds.Frontend.SetProof.RawCollect
end
