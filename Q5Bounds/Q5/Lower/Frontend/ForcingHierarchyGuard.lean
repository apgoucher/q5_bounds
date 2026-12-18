import Q5Bounds.Q5.Lower.Frontend.CodeUnionCollectionFormula
import Q5Bounds.Q5.Lower.Frontend.ForcingHierarchyOwner

/-! # A guarded power set owner and its outgoing membership law -/
noncomputable section
namespace Q5Bounds.Frontend.SetProof.Hierarchy.Power
open Q5Bounds.Q5 Q5Bounds.Q5.Lower
open LaverWA0 YesMetaZFC.Logic YesMetaZFC.Logic.FirstOrder
open CutoffCompactness ScopeCalculus MoveLive
open Source (Deduction)
open Source.Forcing.Realize.Critical
open CodeInduction CodeInduction.Quot
open RawAccessibleNames (guard)
open Proof
open RawUnion (Idx up lower)
open Graph (C litRank)
open ForcedFinish.Link (quantified both)
open Local.RankStep (S B D T)
open private fwd iffIntro raiseRef from Q5Bounds.Q5.Lower.Frontend.CodeCoordOrder
variable {F : Ctx} {Γ : Assumptions F} {d k : Nat}
  {x y z a b u t : Idx F}

open private Quot.moveMem Quot.moveEp from Q5Bounds.Q5.Lower.Frontend.CodeQuotient
open private Local.Owner.renameGuard from Q5Bounds.Q5.Lower.Frontend.CodeOwnerNames

theorem wkSubset (t a : Idx F) :
    (subset t a).weakenFree Kind.raw = subset (up t) (up a) := by
  rw [subset,Compose.weaken,rename_forall,Compose.rImp,Compose.rImp,
    RawCollect.rMem,RawCollect.rMem,Local.Owner.renameGuard]
  rfl

private theorem child :
    Deduction (lit Z H :: liftHyps .raw scope) (guard top) 100 80 := by
  let Δ := lit Z H :: liftHyps .raw scope
  let q := lit (.here : Idx (.raw :: ZF)) (up Z)
  let Ξ := q :: liftHyps .raw Δ
  have i : Deduction Δ (included Z A) 100 6 :=
    contained (b:=H) (.there .here) ((Deduction.hyp .here).enlarge (by decide) (by decide))
  have l : Deduction Ξ (lit .here (up A)) 100 10 := by
    have r : Deduction Ξ q 0 0 := .hyp .here
    apply (((Local.Owner.opened i).weaken q).mp r).enlarge <;> decide +kernel
  have g : Deduction Ξ (guard (nm (up A))) 100 0 :=
    (Deduction.hyp (.there (.there (.there .here)))).enlarge (by decide) le_rfl
  have v : Deduction (lit .here (up A) :: Ξ) (guard top) 100 66 :=
    RawUnion.childGuard (a:=up A) (w:=.here) (by decide) (by decide +kernel)
      (g.weaken _) ((Deduction.hyp .here).enlarge (by decide) (by decide))
  have c : Deduction Δ (Local.RankStep.guardedChildren B) 100 72 := by
    apply (l.cut v).intro.allI.enlarge <;> decide +kernel
  have j : Deduction (Local.RankStep.guardedChildren B :: Δ) (guard top) 100 33 :=
    Local.RankStep.guardI ((Deduction.hyp .here).enlarge (by decide) (by decide))
  apply (c.cut j).enlarge <;> decide +kernel

theorem ownerGuard : Deduction scope (guard top) 100 90 := by
  have c : Deduction scope (Local.RankStep.guardedChildren S) 100 82 := by
    apply child.intro.allI.enlarge <;> decide +kernel
  have j : Deduction (Local.RankStep.guardedChildren S :: scope) (guard top) 100 33 :=
    Local.RankStep.guardI ((Deduction.hyp .here).enlarge (by decide) (by decide))
  apply (c.cut j).enlarge <;> decide +kernel

theorem atCandidate : Merge.pairs candidate 114 :=
  Quot.Input.pairsAdd ((Merge.liftPairs .raw (Quot.Input.pairsAdd Quot.Input.pairsAtContext)).weaken owner)

private theorem literalMono (v : Deduction Γ (included t a) 100 6)
    (m : Deduction Γ (mem x t) 16000 14105) : Deduction Γ (mem x a) 32768 14110 := by
  let Δ := Quot.pick x t :: liftHyps .raw Γ
  have i : Ref Δ ((lit .here (up t)).conj (ep (up x) .here)) := .here
  have r : Deduction Δ (lit .here (up a)) 16000 12 := by
    apply (((Local.Owner.opened v).weaken _).mp (RawUnion.litOfPick i)).enlarge
      <;> exact of_decide_eq_true rfl
  refine RawUnion.takePick (d:=14106) ((memRank ..).trans (by decide))
    (m.enlarge (by decide) (by decide)) ?_
  rw [Quot.moveMem]
  exact (Quot.put r ((RawUnion.eqOfPick i).enlarge (by decide) (by decide))).enlarge
    (by decide) (by decide)

theorem outgoing : Deduction candidate ((mem Z H).imp (subset Z A)) 32768 14125 := by
  let base := mem Z H :: candidate
  let Δ := Quot.pick Z H :: liftHyps .raw base
  let m := mem (.here : Idx (.raw :: .raw :: ZF)) (up (up Z))
  let Ξ := m :: Quot.Input.add Δ
  have i : Ref Ξ ((lit (up .here) (up (up H))).conj (ep (up (up Z)) (up .here))) := by
    rw [← Quot.moveEp]
    exact .there (.there .here)
  have j : Ref Ξ (packet (up (up A)) (up (up H))) :=
    .there (.there (.there (.there (.there .here))))
  have h := contained j (RawUnion.litOfPick i)
  let Θ := ep (up (up Z)) (up .here) :: Ξ
  have p : Merge.pairs Δ 117 :=
    (Merge.liftPairs .raw (atCandidate.weaken (mem Z H))).weaken _
  have y : Merge.pairs Θ 121 := ((Quot.Input.pairsAdd p).weaken _).weaken _
  have a : Deduction Θ (mem .here (up .here)) 16000 14100 :=
    Quot.Move.container (x:=up (up Z)) (y:=up .here) (y.enlarge le_rfl (by decide))
      (by decide) (by decide +kernel) .here (.there .here)
  have k : Deduction Ξ (mem .here (up .here)) 16000 14105 := by
    apply ((RawUnion.eqOfPick i).cut a).enlarge <;> decide +kernel
  have ans := literalMono h k
  have b : Deduction Δ (subset (up Z) (up A)) 32768 14120 := by
    apply ans.intro.intro.allI.enlarge <;> decide +kernel
  have f : Deduction base (mem Z H) 32768 14120 :=
    (Deduction.hyp .here).enlarge (by decide) (by decide)
  have n : Deduction Δ ((subset Z A).weakenFree Kind.raw) 32768 14120 := by
    rw [wkSubset]
    exact b
  apply (RawUnion.takePick (by decide +kernel) f n).intro.enlarge <;> decide +kernel

open private Q5Bounds.Frontend.Sets.rename_exists from Q5Bounds.Frontend.Sets

abbrev marked (a z t u : Idx F) :=
  (lit u t).iff ((lower u t).conj ((lit u a).conj (mem u z)))
abbrev slice (a b z t : Idx F) : Form F :=
  (lower t b).conj ((lower a t).conj
    ((marked (up a) (up z) (up t) .here).forallFreeTop Kind.raw))
abbrev row := slice (up A) (up H) (up Z) .here
abbrev branch := row :: liftHyps .raw negative

namespace Later

abbrev question := mem .here (up Z)
abbrev CtxY : Ctx := .cls :: ZF
abbrev CtxT : Ctx := .raw :: CtxY
abbrev ca : Idx CtxY := .there A
abbrev cb : Idx CtxY := .there H
abbrev cz : Idx CtxY := .there Z
abbrev newClass : Cls CtxY := .fvar .here
abbrev check : Form (.raw :: CtxT) :=
  belongs top ((newClass.weakenFree Kind.raw).weakenFree Kind.raw)
abbrev request : Form (.raw :: CtxT) :=
  (lit .here (up .here)).iff ((lower .here (up .here)).conj
    ((lit .here (up (up ca))).conj check))
abbrev receipt : Form CtxT :=
  (lower .here (up cb)).conj ((lower (up ca) .here).conj (request.forallFreeTop Kind.raw))
abbrev waiting := classLaw question :: liftHyps .cls negative
abbrev received := receipt :: liftHyps .raw waiting

private theorem delivered : Deduction waiting (receipt.existsFreeTop Kind.raw) 5961 136 := by
  have p : Deduction waiting (packet ca cb) 0 0 :=
    .hyp (.there (.there (.there .here)))
  apply (((p.right.right.allEBound (nm ca)).allEBound newClass).mp p.left).enlarge
    <;> decide +kernel

private theorem laterClass :
    Deduction (liftHyps .raw received) (check.iff (mem .here (up (up cz)))) 100 4 := by
  have d : Deduction waiting (classLaw question) 0 0 := .hyp .here
  have k := (d.lift .raw).weaken receipt
  rw [classLaw,underParam,weaken_forall,question,Compose.rIff,RawCollect.rMem,
    RawCollect.rMem] at k
  apply (Local.Owner.opened k).enlarge <;> decide +kernel

private theorem withClass :
    Deduction (liftHyps .raw received) (marked (up (up ca)) (up (up cz)) (up .here) .here)
      100 32 := by
  let m := lit (.here : Idx (.raw :: CtxT)) (up .here)
  let q := (lower (.here : Idx (.raw :: CtxT)) (up .here)).conj
    ((lit .here (up (up ca))).conj (mem .here (up (up cz))))
  have i : Deduction received receipt 0 0 := .hyp .here
  have h := Local.Owner.opened i.right.right
  have a : Deduction (m :: liftHyps .raw received) m 0 0 := .hyp .here
  have b : Deduction (q :: liftHyps .raw received) q 0 0 := .hyp .here
  have v := ((fwd h).weaken m).mp a
  have e := ((fwd laterClass).weaken m).mp v.right.right
  have r := (laterClass.backward.weaken q).mp b.right.right
  have f := v.left.andI (v.right.left.andI e)
  have g := (h.backward.weaken q).mp (b.left.andI (b.right.left.andI r))
  apply (iffIntro f.intro g.intro).enlarge <;> decide +kernel

private theorem converted :
    Deduction received (slice (up ca) (up cb) (up cz) .here) 5961 133 := by
  have v : Deduction received receipt 0 0 := .hyp .here
  apply (v.left.andI (v.right.left.andI withClass.allI)).enlarge <;> decide +kernel

theorem restriction : Deduction negative (row.existsFreeTop Kind.raw) 5961 144 := by
  apply Local.Owner.byClass (D:=question)
  · rw [Compose.weaken,Q5Bounds.Frontend.Sets.rename_exists,row,slice,Compose.rConj,
      Compose.rConj,rename_forall,marked,Compose.rIff,Compose.rConj,Compose.rConj,RawCollect.rMem]
    exact Local.Owner.replaceBody delivered converted (by decide +kernel) (by decide +kernel)
  all_goals decide +kernel
end Later

/-! ## Reading the two columns of the restriction -/

abbrev IJ : Ctx := .raw :: ZF
abbrev JX : Ctx := .raw :: IJ
abbrev IS : Idx IJ := .here
abbrev IZ : Idx IJ := up Z
abbrev IA : Idx IJ := up A
abbrev IH : Idx IJ := up H
abbrev memberZ := lit .here (up IZ) :: liftHyps .raw branch
abbrev memberA := Quot.pick .here (up IA) :: liftHyps .raw memberZ

theorem atSlice : Merge.pairs branch 117 :=
  (Merge.liftPairs .raw (atCandidate.weaken _)).weaken _

theorem atZ : Merge.pairs memberZ 119 :=
  (Merge.liftPairs .raw atSlice).weaken _

theorem atA : Merge.pairs memberA 121 :=
  (Merge.liftPairs .raw atZ).weaken _

theorem orderAtA : RawUnion.OrderTests memberA 123 := by
  have i : RawUnion.OrderTests candidate 114 :=
    ((RawUnion.tests.lift.weaken _).lift.weaken _).lift.weaken _
  have j : RawUnion.OrderTests branch 117 := (i.weaken _).lift.weaken _
  have k : RawUnion.OrderTests memberA 121 := (j.lift.weaken _).lift.weaken _
  exact ⟨k.down.enlarge le_rfl (by decide),k.trans.enlarge le_rfl (by decide)⟩

private theorem rowAt :
    Deduction (liftHyps .raw branch) (marked (up IA) (up IZ) (up IS) .here) 100 4 := by
  have i : Deduction branch row 0 0 := .hyp .here
  apply (Local.Owner.opened i.right.right).enlarge <;> decide +kernel

private theorem member_in_z :
    Deduction memberZ (mem .here (up IZ)) 16000 14003 := by
  have r := Diagonal.reflexive (Γ:=memberZ) .here (by decide) (by decide +kernel)
    (atZ.enlarge le_rfl (by decide))
  exact Quot.put ((Deduction.hyp .here).enlarge (by decide) (by decide)) r

private theorem member_in_a :
    Deduction memberZ (mem .here (up IA)) 16000 14010 := by
  have g : Deduction memberZ (guard (nm (up IZ))) 100 0 :=
    (Deduction.hyp (.there (.there (.there .here)))).enlarge (by decide) le_rfl
  have h := RawUnion.childGuard (w:=.here) (by decide) (by decide +kernel) g
    ((Deduction.hyp .here).enlarge (by decide) (by decide))
  have s : Deduction negative (subset Z A) 0 0 := .hyp .here
  have o := s.lift .raw
  rw [wkSubset] at o
  have d := (Local.Owner.opened (o.weaken row)).weaken (lit .here (up IZ))
  apply ((d.mp h).mp member_in_z).enlarge <;> decide +kernel

private theorem insideZ : Deduction memberA (mem .here (up (up IZ))) 16000 1750 := by
  have i : Ref memberA ((lit .here (up (up IA))).conj (ep (up .here) .here)) := .here
  have q := RawUnion.eqOfPick i
  let Θ := ep (up (.here : Idx JX)) .here :: memberA
  have r : Deduction Θ (ep .here (up .here)) 16000 1730 :=
    Quot.Move.swap ((atA.weaken _).enlarge le_rfl (by decide))
      (by decide) (by decide +kernel) .here
  have w : Deduction memberA (ep .here (up .here)) 16000 1740 := by
    apply (q.cut r).enlarge
    · have x := epRank (up (.here : Idx JX)) .here
      have y := epRank (.here : Idx (.raw :: JX)) (up .here)
      simp only [formulaRank]
      omega
    · decide
  exact (Quot.put (z:=up .here) ((Deduction.hyp (.there .here)).enlarge
    (by decide) (by decide)) w).enlarge le_rfl (by decide)

private theorem markedAtA :
    Deduction memberA (marked (up (up IA)) (up (up IZ)) (up (up IS)) .here) 100 8 := by
  -- The new raw slot for the member of A must also index the point test.
  have v : Deduction branch row 0 0 := .hyp .here
  have s := (v.lift .raw).weaken (lit .here (up IZ))
  rw [Compose.weaken,row,slice,Compose.rConj,Compose.rConj,rename_forall,
    marked,Compose.rIff,Compose.rConj,Compose.rConj,RawCollect.rMem] at s
  apply ((Local.Owner.opened s.right.right).weaken _).enlarge <;> decide +kernel

private theorem storedChild :
    Deduction memberA (mem (up .here) (up (up IS))) 16000 1770 := by
  have q : Ref memberA ((lit .here (up (up IA))).conj (ep (up .here) .here)) := .here
  have h := RawUnion.litOfPick q
  have i : Deduction memberA (lower (up (up IA)) (up (up IS))) 6000 10 := by
    have w : Deduction branch row 0 0 := .hyp .here
    have y := ((w.right.left.lift .raw).weaken (lit .here (up IZ))).lift .raw
    apply (y.weaken _).enlarge <;> decide +kernel
  have l := orderAtA.step h i
  have k : Deduction memberA (lit .here (up (up IS))) 16000 1760 := by
    apply (markedAtA.backward.mp (l.andI (h.andI insideZ))).enlarge <;> decide +kernel
  exact (Quot.put k ((RawUnion.eqOfPick q).enlarge (by decide) (by decide))).enlarge
    le_rfl (by decide)

private theorem leftColumn : Deduction branch (col IZ IS) 32768 14020 := by
  have hit : Deduction memberZ (mem .here (up IS)) 32768 14014 := by
    refine RawUnion.takePick (d:=14010) ((memRank ..).trans (by decide))
      (member_in_a.enlarge (by decide) le_rfl) ?_
    rw [Quot.moveMem]
    exact storedChild.enlarge (by decide) (by decide)
  apply hit.intro.allI.enlarge <;> decide +kernel

private theorem rightColumn :
    Deduction branch (col IS IZ) 32768 14020 ∧ Deduction branch (included IS IA) 100 20 := by
  let m := lit (.here : Idx JX) (up IS)
  have h : Deduction (m :: liftHyps .raw branch) m 0 0 := .hyp .here
  have q := ((fwd rowAt).weaken m).mp h
  constructor
  · apply q.right.right.intro.allI.enlarge <;> decide +kernel
  · apply q.right.left.intro.allI.enlarge <;> decide +kernel

private theorem chosen : Deduction branch (mem IZ IH) 32768 14040 := by
  obtain ⟨r,b⟩ := rightColumn
  have h := Merge.byColumns IZ IS (atSlice.enlarge le_rfl (by decide))
    (by decide) (by decide +kernel)
  have e : Deduction branch (ep IZ IS) 32768 14025 := by
    apply ((h.mp leftColumn).mp r).enlarge <;> decide +kernel
  have v : Ref branch (packet IA IH) := .there (.there (.there .here))
  have l : Deduction branch row 0 0 := .hyp .here
  have f : Deduction branch (lit IS IH) 32768 14025 := by
    apply ((pointAt v IS).backward.mp (l.left.andI b)).enlarge <;> decide +kernel
  rw [memOpen]
  change Deduction branch ((Quot.pick IZ IH).existsFreeTop Kind.raw) 32768 14040
  have u : Deduction branch ((Quot.pick IZ IH).instantiateFreeTop (nm IS)) 32768 14030 := by
    rw [Compose.atRaw,Quot.pick,Compose.rConj,Compose.rEp]
    apply (f.andI e).enlarge <;> decide +kernel
  obtain ⟨t,rt,dt⟩ := u
  refine ⟨.exI (Quot.pick IZ IH) (nm IS) t,?_,?_⟩
  · rw [rank_exI]
    exact max_le rt ((Nat.add_le_add_right (max_le (by decide)
      (pickRank IZ IH)) 2).trans (by decide))
  · rw [height_exI]; omega

theorem incoming : Deduction candidate ((subset Z A).imp (mem Z H)) 32768 14045 := by
  have t : Deduction branch ((mem Z H).weakenFree Kind.raw) 32768 14040 := by
    rw [Quot.moveMem]
    exact chosen
  apply (Later.restriction.exE (q:=mem Z H) t).intro.enlarge <;> decide +kernel

abbrev description : Form B :=
  ((guard top).imp (both ((mem Z H).imp (subset Z A))
    ((subset Z A).imp (mem Z H)))).forallFreeTop Kind.raw

theorem describe : Deduction scope description 32768 14131 := by
  have b := RawUnion.pairIntro (P:=(mem Z H).imp (subset Z A)) (Q:=(subset Z A).imp (mem Z H))
    (by decide +kernel) (by decide +kernel) outgoing (incoming.enlarge le_rfl (by decide))
  apply b.intro.allI.enlarge <;> decide +kernel

theorem existsAt : Deduction source (quantified description) 32768 14145 := by
  have g := ownerGuard.enlarge (show 100 ≤ 32768 by decide) (show 90 ≤ 14131 by decide)
  have k := RawUnion.freshWitness (P:=description) (by decide +kernel) g describe
  have p := obtainOwner.weaken (guard top)
  apply (p.exE (q:=quantified description) k).enlarge <;> decide +kernel

theorem ground : Deduction context
    (GraphKit.ambient (PureZFCore.sentence .powerSet) Fin.elim0) 32768 14147 := by
  apply existsAt.intro.allI.enlarge <;> decide +kernel

theorem atSetup : Deduction ForcedFinish.start
    (Line.read (PureZFCore.sentence .powerSet) Fin.elim0) 32768 14157 :=
  Local.Vacant.closedAtSetup (p:=PureZFCore.sentence .powerSet) ground

end Q5Bounds.Frontend.SetProof.Hierarchy.Power
end
