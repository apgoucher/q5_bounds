import Q5Bounds.Q5.Lower.Frontend.CodePathSeparate

/-! # An outer owner for all literal subsets

Keep the reusable restriction field from the original declaration. Its
class argument can be supplied after the power set owner has been issued.
-/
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

abbrev included (t a : Idx F) : Form F :=
  ((lit .here (up t)).imp (lit .here (up a))).forallFreeTop Kind.raw

abbrev point (a b t : Idx F) :=
  (lit t b).iff ((lower t b).conj (included t a))

abbrev service (b : Idx F) :=
  ScopedFinite.restriction (nm b) (ScopedFinite.subsetDescriptor F)

abbrev packet (a b : Idx F) : Form F :=
  (lower a b).conj (((point (up a) (up b) .here).forallFreeTop Kind.raw).conj (service b))

abbrev owner : Form B := packet (up .here) .here
abbrev test : Form (.raw :: S) := included .here (up .here)
abbrev law : Form D := classLaw test
abbrev classified := law :: liftHyps .cls Local.RankStep.base
abbrev arg : Idx T := .there (.there .here)
abbrev pub : Form T :=
  (lower arg .here).conj ((Local.RankStep.ownerLaw.forallFreeTop Kind.raw).conj
    ((service .here).conj (RawCollect.one (.there .here) .here |>.conj .truth)))
abbrev opened := pub :: liftHyps .raw classified

private theorem obtainPacket :
    Deduction classified (pub.existsFreeTop Kind.raw) 5961 136 := by
  have ht : GraphKit.Outer.test ∈ GraphKit.standard requests := List.mem_append_right _ (.head _)
  have h := ((Source.Forcing.Realize.Critical.test ht).lift .raw).lift .cls
  have t := (((h.allEBound Local.RankStep.a).allEBound Local.RankStep.X).allEBound
    Local.RankStep.X).weaken law
  apply t.enlarge <;> decide +kernel

private theorem compareAt :
    Deduction (liftHyps .raw opened) (point (up arg) (up .here) .here) 100 20 := by
  have d : Deduction classified law 0 0 := .hyp .here
  have s : Deduction opened ((Local.RankStep.elemX.iff (included .here (up arg))).forallFreeTop
      Kind.raw) 0 2 := (d.lift .raw).weaken pub
  have a : Deduction opened pub 0 0 := .hyp .here
  have x := Local.Owner.opened s
  have y := Local.Owner.opened a.right.left
  let m := lit (.here : Idx (.raw :: T)) (up .here)
  let o := (lower (.here : Idx (.raw :: T)) (up .here)).conj (included .here (up arg))
  have r : Deduction (m :: liftHyps .raw opened) m 0 0 := .hyp .here
  have q : Deduction (o :: liftHyps .raw opened) o 0 0 := .hyp .here
  have f := ((fwd y).weaken m).mp r
  have fw := (f.left.andI (((fwd x).weaken m).mp f.right)).intro
  have bw := ((y.backward.weaken o).mp
    (q.left.andI ((x.backward.weaken o).mp q.right))).intro
  apply (iffIntro fw bw).enlarge <;> decide +kernel

private theorem converted : Deduction opened (packet arg .here) 5961 133 := by
  have p : Deduction opened pub 0 0 := .hyp .here
  apply (p.left.andI (compareAt.allI.andI p.right.right.left)).enlarge <;> decide +kernel

theorem obtainOwner :
    Deduction Local.RankStep.base (owner.existsFreeTop Kind.raw) 5961 144 := by
  apply Local.Owner.byClass (D:=test)
  · exact Local.Owner.replaceBody obtainPacket converted (by decide +kernel) (by decide +kernel)
  all_goals decide +kernel

abbrev source := Quot.Input.add context
abbrev scope := owner :: liftHyps .raw source
abbrev ZF : Ctx := .raw :: B
abbrev Z : Idx ZF := .here
abbrev A : Idx ZF := .there (.there .here)
abbrev H : Idx ZF := .there .here
abbrev candidate := Quot.Input.add scope
abbrev subset (z a : Idx F) : Form F :=
  ((guard top).imp ((mem .here (up z)).imp (mem .here (up a)))).forallFreeTop Kind.raw
abbrev negative := subset Z A :: candidate

theorem pointAt (h : Ref Γ (packet a b)) (v : Idx F) : Deduction Γ (point a b v) 100 3 := by
  have i : Deduction Γ ((point (up a) (up b) .here).forallFreeTop Kind.raw) 80 2 := by
    apply (Deduction.hyp h).right.left.enlarge _ le_rfl
    have c : formulaRank (service b) ≤ 12 := ScopedFinite.restrictionRank _ _
    have r : formulaRank ((point (up a) (up b) .here).forallFreeTop Kind.raw) ≤ 20 :=
      of_decide_eq_true rfl
    have l : formulaRank (lower a b) = 0 := rfl
    simp only [formulaRank,l]
    omega
  have j := i.allE (nm v)
  rw [Compose.atRaw,point,Compose.rIff,Compose.rConj,included,rename_forall,Compose.rImp] at j
  exact j.enlarge (of_decide_eq_true rfl) le_rfl

theorem contained (h : Ref Γ (packet a b)) (v : Deduction Γ (lit t b) 100 1) :
    Deduction Γ (included t a) 100 6 := by
  apply ((fwd (pointAt h t)).mp v).right.enlarge <;> exact of_decide_eq_true rfl

end Q5Bounds.Frontend.SetProof.Hierarchy.Power
end
