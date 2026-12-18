import Q5Bounds.Q5.Lower.Frontend.ForcingGraphEntryFront
import Q5Bounds.Q5.Lower.Frontend.ForcingGraphEdge

/-! # Opening quotient membership before reading the graph key -/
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

theorem picked (l : RawSeparate.Laws Γ e) (ed : e ≤ 26000)
    (small : F.length ≤ 18) (short : Γ.length ≤ 18)
    (ga : H Γ a 26000) (s : D Γ (safe g a b) 26000)
    (hx : H Γ x 26000) (hy : H Γ y 26000) (ht : H Γ t 26000)
    (o : D Γ (orderedAt x y t) 26000) (m : D Γ (mem t b) 26000) :
    D Γ (stored g a x y) 30000 := by
  let q := Quot.pick t b
  let Δ := q :: liftHyps .raw Γ
  have a1 : Deduction Δ ((lit .here (up b)).conj (ep (up t) .here)) 0 0 := .hyp .here
  have i := epRank (up t) .here
  have w : Point Δ (up x) (up y) (up t) .here 26100 := by
    refine ⟨fun P hP => (((l.lift .raw).weaken q) P hP).enlarge le_rfl (by omega),
      ((hx.lift .raw).weaken q).enlarge le_rfl (by decide),
      ((hy.lift .raw).weaken q).enlarge le_rfl (by decide),
      ((ht.lift .raw).weaken q).enlarge le_rfl (by decide),?_,?_⟩
    · have z := (o.lift .raw).weaken q
      rw [Compose.weaken,rOrderedAt] at z
      exact z.enlarge le_rfl (by decide)
    · apply a1.right.enlarge _ (by decide)
      simp only [formulaRank,litRank,K]; omega

  have t1 : D Δ (selectPair (up g) (up a) .here) 26100 := by
    apply (((Local.Owner.opened s).weaken q).mp a1.left).enlarge _ (by decide)
    have p := selectRank (up g) (up a) .here
    simp only [formulaRank,litRank,K]; omega
  have out : D Δ ((stored g a x y).weakenFree Kind.raw) 27140 := by
    rw [Compose.weaken,rStored]
    exact selectAt w (by decide) (by simp; omega)
      (by simp only [Δ,List.length_cons,liftHyps,List.length_map]; omega)
      (((ga.lift .raw).weaken q).enlarge le_rfl (by decide)) t1
  rw [memOpen] at m
  apply (m.exE (b:=q) (q:=stored g a x y) out).enlarge _ (by decide)
  have r : formulaRank q ≤ 18 := pickRank ..
  have f := rankStored g a x y
  unfold K; omega

theorem front (l : RawSeparate.Laws Γ e) (ed : e ≤ 25000)
    (small : F.length ≤ 16) (short : Γ.length ≤ 16)
    (ga : H Γ a 25000) (s : D Γ (safe g a b) 25000)
    (hx : H Γ x 25000) (hy : H Γ y 25000) (h : D Γ (J b x y) 25000) :
    D Γ (stored g a x y) 50000 := by
  rw [readJ] at h
  let P := cell (up b) (up x) (up y) .here
  let Δ := P :: guard top :: liftHyps .raw Γ
  have z : D Δ P 0 := (Deduction.hyp .here).enlarge (Nat.zero_le _) le_rfl
  obtain ⟨o,m⟩ := extract z

  have c := ((s.lift .raw).weaken (guard top)).weaken P
  rw [Compose.weaken,rSafe] at c
  have t : D Δ ((stored g a x y).weakenFree Kind.raw) 30000 := by
    rw [Compose.weaken,rStored]
    refine picked (((l.lift .raw).weaken (guard top)).weaken P) (by omega)
      (by simp; omega) (by simp only [Δ,List.length_cons,liftHyps,List.length_map]; omega)
      ?_ (c.enlarge le_rfl (by decide)) ?_ ?_ (t:=.here) ?_
      (o.enlarge le_rfl (by decide)) (m.enlarge le_rfl (by decide))
    · exact ((((ga.lift .raw).weaken (guard top)).weaken P)).enlarge le_rfl (by decide)
    · exact ((((hx.lift .raw).weaken (guard top)).weaken P)).enlarge le_rfl (by decide)
    · exact ((((hy.lift .raw).weaken (guard top)).weaken P)).enlarge le_rfl (by decide)
    · exact (Deduction.hyp (.there .here)).enlarge (by decide) (by decide)
  have r : formulaRank P ≤ 160 := rankCell ..
  have k := rankStored g a x y
  apply (ForcedFinish.Link.useBlock 1 P (stored g a x y) (Γ:=Γ) (k:=K)
    (by decide) ((Nat.add_le_add_right (Nat.add_le_add_right r 20) 8).trans (by decide))
    ((Nat.add_le_add_right k 20).trans (by decide)) h t).enlarge le_rfl (by decide)

end Q5Bounds.Frontend.SetProof.GraphCollect.Stored
end
