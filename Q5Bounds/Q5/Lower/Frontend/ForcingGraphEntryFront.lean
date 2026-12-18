import Q5Bounds.Q5.Lower.Frontend.ForcingGraphEntryBase

/-! # Decoding a stored quotient entry using literal safety -/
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

structure Point (Γ : Assumptions F) (x y t p : Idx F) (d : Nat) : Prop where
  l : RawSeparate.Laws Γ d
  hx : H Γ x d
  hy : H Γ y d
  ht : H Γ t d
  ord : D Γ (orderedAt x y t) d
  eq : D Γ (ep t p) d

theorem Point.push (h : Point Γ x y t p d) (q : Form (.raw :: F)) :
    Point (q :: liftHyps .raw Γ) (up x) (up y) (up t) (up p) (d+2) := by
  refine ⟨(h.l.lift .raw).weaken q, (h.hx.lift .raw).weaken q,
    (h.hy.lift .raw).weaken q,(h.ht.lift .raw).weaken q,?_,?_⟩
  · have w := (h.ord.lift .raw).weaken q
    rw [Compose.weaken,rOrderedAt] at w
    exact w
  · have w := (h.eq.lift .raw).weaken q
    rw [Compose.weaken,rEp] at w
    exact w

private theorem pad {P : Form F} (h : D Γ P d) (j : d ≤ e) : D Γ P e :=
  h.enlarge le_rfl j

theorem Point.atLiteral (h : Point Γ x y t p d) (hp : H Γ p d) :
    D Γ (orderedAt x y p) (d+514) := by
  have i := reflexive h.l le_rfl h.hx
  have j := reflexive h.l le_rfl h.hy
  exact replaceOrd (d:=d+2) h.l (by omega) (pad h.hx (by omega)) (pad h.hy (by omega))
    (pad h.ht (by omega)) (pad h.hx (by omega)) (pad h.hy (by omega))
    (pad hp (by omega)) i j (pad h.eq (by omega)) (pad h.ord (by omega))

private theorem rawAt (h : Point Γ x y t p d) (hd : 10 ≤ d)
    (m : D Γ (lit u a) d) (hu : H Γ u d) (r : Ref Γ (rowAt g u v p)) :
    D Γ (stored g a x y) (d+1024) := by
  have z : Deduction Γ (rowAt g u v p) 0 0 := .hyp r
  unfold rowAt at z
  have R := orderedRank u v p
  have f : formulaRank (ScopeCalculus.edge (.fvar g) (nm u) (nm v)) = 0 := rfl
  have hv : H Γ v d := z.right.left.enlarge (by
    simp only [formulaRank,f,guardRank,K]; omega) (by omega)
  have hp : H Γ p d := z.right.right.left.enlarge (by
    simp only [formulaRank,f,guardRank,K]; omega) (by omega)
  have o : D Γ (orderedAt u v p) d := z.right.right.right.enlarge (by
    simp only [formulaRank,f,guardRank,K]; omega) (by omega)
  obtain ⟨i,j⟩ := decode (d:=d+514) h.l (by omega) (pad h.hx (by omega))
    (pad h.hy (by omega)) (pad hu (by omega)) (pad hv (by omega))
    (pad hp (by omega)) (h.atLiteral hp) (pad o (by omega))
  have w : D Γ (raw g a x y u v) (d+1022) := by
    apply (m.andI (z.left.andI (hv.andI (i.andI j)))).enlarge _ (by omega)
    have s := epRank x u
    have b := epRank y v
    simp only [formulaRank,f,guardRank,litRank,K]
    omega
  exact pack w

theorem selectAt (h : Point Γ x y t p d) (hd : 1000 ≤ d)
    (small : F.length ≤ 19) (short : Γ.length ≤ 19)
    (ga : H Γ a d) (s : D Γ (selectPair g a p) d) :
    D Γ (stored g a x y) (d+1040) := by
  let q := (lit .here (up a)).conj (candidate (up g) .here (up p))
  let Δ := q :: liftHyps .raw Γ
  have w : Deduction Δ ((lit .here (up a)).conj (candidate (up g) .here (up p))) 0 0 :=
    .hyp .here
  have r := candidateRank (up g) .here (up p)
  have m : D Δ (lit .here (up a)) (d+2) := w.left.enlarge (by
    simp only [formulaRank,litRank,K]; omega) (by omega)
  have j := Local.RankStep.hereditaryChildren (Γ:=Δ)
    (by simp; omega) (by simp only [Δ,List.length_cons,liftHyps,List.length_map]; omega)
  unfold hereditary at j
  have hh : D Δ (((lit .here (up (up a))).imp (guard top)).forallFreeTop Kind.raw) (d+3) := by
    apply ((j.allE (nm (up a))).mp ((ga.lift .raw).weaken q)).enlarge (of_decide_eq_true rfl)
    omega
  have hu : H Δ .here (d+5) := by
    apply ((hh.allE top).mp m).enlarge (of_decide_eq_true rfl)
    omega
  let z := rowAt (up (up g)) (up (.here : Idx (.raw :: F))) .here (up (up p))
  have u : Point Δ (up x) (up y) (up t) (up p) (d+5) := by
    have v := h.push q
    exact ⟨fun p hp => (v.l p hp).enlarge le_rfl (by omega),
      pad v.hx (by omega),pad v.hy (by omega),pad v.ht (by omega),
      pad v.ord (by omega),pad v.eq (by omega)⟩

  have m1 : D Δ (lit .here (up a)) (d+5) := pad m (by omega)
  have o : D (z :: liftHyps .raw Δ)
      ((stored (up g) (up a) (up x) (up y)).weakenFree Kind.raw) (d+7+1024) := by
    rw [Compose.weaken,rStored]
    exact rawAt (u.push z) (by omega) ((m1.lift .raw).weaken z)
      ((hu.lift .raw).weaken z) (v:=.here) .here
  have c : D Δ (candidate (up g) .here (up p)) (d+2) := w.right.enlarge (by
    simp only [formulaRank,litRank,K]; omega) (by omega)
  have i : D Δ ((stored g a x y).weakenFree Kind.raw) (d+1036) := by
    rw [Compose.weaken,rStored]
    apply (c.exE (b:=z) (q:=stored (up g) (up a) (up x) (up y)) o).enlarge _ (by omega)
    have b : formulaRank z ≤ 150 := rowRank ..
    have e := rankStored (up g) (up a) (up x) (up y)
    unfold K; omega
  apply (s.exE (b:=q) (q:=stored g a x y) i).enlarge _ (by omega)
  have e := rankStored g a x y
  simp only [q,formulaRank,litRank,K]; omega

end Q5Bounds.Frontend.SetProof.GraphCollect.Stored
end
