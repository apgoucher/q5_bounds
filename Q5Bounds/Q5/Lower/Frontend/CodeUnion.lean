import Q5Bounds.Q5.Lower.Frontend.CodeUnionForward
import Q5Bounds.Q5.Lower.Frontend.CodeSetTheory

/-! # Transport a quotient member along a literal path and apply both order tests -/
noncomputable section
namespace Q5Bounds.Frontend.SetProof.RawUnion
open Q5Bounds.Q5.Lower
open LaverWA0 YesMetaZFC.Logic YesMetaZFC.Logic.FirstOrder
open CutoffCompactness ScopeCalculus MoveLive
open Source (Deduction)
open Source.Forcing.Realize.Critical
open CodeInduction CodeInduction.Quot
open RawAccessibleNames (guard)
open Proof
open Source.Forcing.Realize.Critical.Local.RankStep (S B D T)
variable {F : Ctx} {Γ : Assumptions F} {k d : Nat}
  {x y z a b t w : Idx F}

open ForcedFinish.Link (both quantified)
open private Quot.moveMem Quot.moveEp from Q5Bounds.Q5.Lower.Frontend.CodeQuotient
open private Q5Bounds.Q5.Lower.GraphKit.transitivity Q5Bounds.Q5.Lower.GraphKit.containment
  from Q5Bounds.Q5.Lower.GraphFacts

def containment (F : Ctx) : Form F :=
  (((lit .here (.there .here)).imp (lower .here (.there .here))).forallFreeTop Kind.raw
    |>.forallFreeTop Kind.raw)

def transitive (F : Ctx) : Form F :=
  (((lower .here (.there .here)).imp ((lower (.there .here) (.there (.there .here))).imp
    (lower .here (.there (.there .here))))).forallFreeTop Kind.raw
    |>.forallFreeTop Kind.raw |>.forallFreeTop Kind.raw)

structure OrderTests (Γ : Assumptions F) (d : Nat) : Prop where
  down : Deduction Γ (containment F) 5961 d
  trans : Deduction Γ (transitive F) 5961 d

theorem tests : OrderTests context 108 := by
  have c : GraphKit.Test.deduction Q5Bounds.Q5.Lower.GraphKit.containment ∈
      GraphKit.standard requests := List.mem_append_left _ (.tail _ (.head _))
  have t : GraphKit.Test.deduction Q5Bounds.Q5.Lower.GraphKit.transitivity ∈
      GraphKit.standard requests := List.mem_append_left _ (.tail _ (.tail _ (.head _)))
  exact ⟨Source.Forcing.Realize.Critical.test c,Source.Forcing.Realize.Critical.test t⟩

theorem OrderTests.lift (o : OrderTests Γ d) : OrderTests (liftHyps .raw Γ) (d+1) :=
  ⟨o.down.lift .raw,o.trans.lift .raw⟩

theorem OrderTests.weaken (o : OrderTests Γ d) (q : Form F) : OrderTests (q :: Γ) (d+1) :=
  ⟨o.down.weaken q,o.trans.weaken q⟩

theorem OrderTests.step (o : OrderTests Γ 123)
    (h : Deduction Γ (lit t a) 100 1) (i : Deduction Γ (lower a b) 6000 d) :
    Deduction Γ (lower t b) 6000 (max d 127+1) := by
  have y : Deduction Γ ((lit t a).imp (lower t a)) 5961 125 := by
    apply ((o.down.allEBound (nm a)).allEBound (nm t)).enlarge <;> exact of_decide_eq_true rfl
  have v : Deduction Γ ((lower t a).imp ((lower a b).imp (lower t b))) 5961 126 := by
    apply (((o.trans.allEBound (nm b)).allEBound (nm a)).allEBound (nm t)).enlarge
      <;> exact of_decide_eq_true rfl
  exact ((v.mp (y.mp h)).mp i).enlarge (by decide) le_rfl

theorem store (o : OrderTests Γ 123) (h : Ref Γ (law a b))
    (l : Deduction Γ (lit w a) 100 1) (r : Deduction Γ (lit t w) 100 1) :
    Deduction Γ (lit t b) 6000 135 := by
  have x : Deduction Γ (law a b) 0 0 := .hyp h
  have p : Deduction Γ (path t a) 6000 4 := by
    let body := (lit .here (up a)).conj (lit (up t) .here)
    have m' : Deduction Γ (body.instantiateFreeTop (nm w)) 6000 3 :=
      (l.andI r).enlarge (of_decide_eq_true rfl) le_rfl
    obtain ⟨m,mr,mh⟩ := m'
    refine ⟨.exI body (nm w) m,?_,?_⟩
    · rw [rank_exI]; exact max_le mr (of_decide_eq_true rfl)
    · rw [height_exI]; omega
  have ab : Deduction Γ (lower a b) 6000 1 := x.left.enlarge (of_decide_eq_true rfl) le_rfl
  have u := o.step r (o.step l ab)
  apply ((lawAt h t).backward.mp (u.andI p)).enlarge <;> exact of_decide_eq_true rfl

abbrev negative := joined Z A :: candidate
abbrev witness := mem (up Z) .here :: mem .here (up A) :: guard top :: liftHyps .raw negative
abbrev v : Idx (.raw :: CtxZ) := .here
abbrev firstRep := Quot.pick v (up A) :: liftHyps .raw witness
abbrev secondRep := Quot.pick (up (up Z)) .here :: liftHyps .raw firstRep

theorem orderAtReps : OrderTests secondRep 123 := by
  have start : OrderTests candidate 114 :=
    (((tests.lift.weaken _).lift.weaken _).lift.weaken _)
  have first : OrderTests witness 119 :=
    ((((start.weaken _).lift.weaken _).weaken _).weaken _)
  exact (first.lift.weaken _).lift.weaken _

theorem transfer : Deduction firstRep (mem (up (up Z)) .here) 32768 14102 := by
  have i : Ref firstRep ((lit .here (up (up A))).conj (ep (up v) .here)) := .here
  have step := eqOfPick i
  let Δ := ep (up v) .here :: firstRep
  have p : Merge.pairs witness 119 :=
    (((Merge.liftPairs .raw (atCandidate.weaken _)).weaken _).weaken _).weaken _
  have r : Merge.pairs Δ 122 := ((Merge.liftPairs .raw p).weaken _).weaken _
  have m : Ref Δ (mem (up (up Z)) (up v)) := by
    unfold Δ
    rw [← Quot.moveMem]
    exact .there (.there .here)
  have u := Quot.Move.container (x:=up v) (y:=.here) (r.enlarge le_rfl (by decide))
    (by decide) (by decide) .here m
  apply (step.cut u).enlarge _ (by decide)
  have s := epRank (up v) .here
  have q := memRank (up (up Z)) .here
  simp only [formulaRank]; omega

theorem fromLiteral : Deduction secondRep (mem (up (up (up Z))) (up (up (up H)))) 32768 203 := by
  have h : Ref secondRep (law (up (up (up A))) (up (up (up H)))) :=
    .there (.there (.there (.there (.there (.there (.there .here))))))
  have i : Ref secondRep ((lit .here (up .here)).conj (ep (up (up (up Z))) .here)) :=
    .here
  have l : Deduction secondRep (lit (up .here) (up (up (up A)))) 100 1 := by
    have g : Deduction secondRep
        ((lit (up .here) (up (up (up A)))).conj (ep (up (up v)) (up .here))) 0 0 := by
      rw [← Quot.moveEp]
      exact .hyp (.there .here)
    apply g.left.enlarge _ le_rfl
    have r := epRank (up (up v)) (up .here)
    have z : formulaRank (lit (up .here) (up (up (up A)))) = 0 := rfl
    simp only [formulaRank,z]; omega
  have hit := store orderAtReps h l (litOfPick i)
  exact (Quot.put (d:=200) (hit.enlarge (by decide) (by decide))
    ((eqOfPick i).enlarge (by decide) (by decide))).enlarge (by decide) le_rfl

theorem incoming : Deduction candidate ((joined Z A).imp (mem Z H)) 32768 14233 := by
  have s : Deduction firstRep (mem (up (up Z)) (up (up H))) 32768 14106 := by
    refine takePick ((memRank ..).trans (by decide)) transfer ?_
    rw [Quot.moveMem]
    exact fromLiteral.enlarge le_rfl (by decide)
  have t : Deduction witness (mem (up Z) (up H)) 32768 14110 := by
    refine takePick (b:=up A) (z:=v) (d:=14106) ((memRank ..).trans (by decide))
      ((Deduction.hyp (.there .here)).enlarge (by decide) (by decide)) ?_
    rw [Quot.moveMem]
    exact s
  have m : Deduction negative (mem Z H) 32768 14232 := by
    refine ForcedFinish.Link.Accept.Natural.deliver (d:=14200)
      (a:=mem .here (up A)) (b:=mem (up Z) .here)
      ((memRank ..).trans (by decide)) ((memRank ..).trans (by decide))
      ((memRank ..).trans (by decide))
      ((Deduction.hyp .here).enlarge (by decide) (by decide)) ?_
    rw [Quot.moveMem]
    exact t.enlarge le_rfl (by decide)
  apply m.intro.enlarge _ le_rfl
  have r := joinedRank Z A
  have s := memRank Z H
  simp only [formulaRank]; omega

open ForcedFinish.Link (both quantified)
abbrev atMember : Form CtxZ := both ((mem Z H).imp (joined Z A)) ((joined Z A).imp (mem Z H))
abbrev description : Form B := ((guard top).imp atMember).forallFreeTop Kind.raw

theorem descRank : formulaRank description ≤ 256 := by
  have a := joinedRank Z A
  have b := memRank Z H
  have g : formulaRank (guard (top : Raw CtxZ)) = 11 := rfl
  simp only [description,atMember,both,formulaRank_all,formulaRank,g]
  omega

theorem describe : Deduction scope description 32768 14239 := by
  have a := joinedRank Z A
  have b := memRank Z H
  have m : Deduction candidate atMember 32768 14237 := by
    apply pairIntro _ _ (outgoing.enlarge le_rfl (by decide)) incoming
    all_goals rw [formulaRank]; omega
  have g : formulaRank (guard (top : Raw CtxZ)) = 11 := rfl
  apply m.intro.allI.enlarge _ le_rfl
  simp only [atMember,both,formulaRank,g]
  omega

theorem existsAt : Deduction withSource (quantified description) 32768 14247 := by
  have g := ownerGuard.enlarge (show 100 ≤ 32768 by decide) (show 82 ≤ 14239 by decide)
  have body := freshWitness (descRank.trans (by decide)) g describe
  have chosen := obtainOwner.weaken (guard top)
  apply (chosen.exE (q:=quantified description) body).enlarge _ (by decide)
  have c := descRank
  have m : formulaRank owner ≤ 100 := by decide +kernel
  have u : formulaRank (guard (top : Raw B)) = 11 := rfl
  simp only [quantified,description,formulaRank_all,formulaRank,u] at c m ⊢
  omega

theorem ground : Deduction context
    (GraphKit.ambient (PureZFCore.sentence .union) Fin.elim0) 32768 14249 := by
  have c := descRank
  have u : formulaRank (guard (top : Raw B)) = 11 := rfl
  have v : formulaRank (guard (top : Raw S)) = 11 := rfl
  apply existsAt.intro.allI.enlarge _ le_rfl
  simp only [quantified,description,formulaRank_all,formulaRank,u,v] at c ⊢
  omega

end Q5Bounds.Frontend.SetProof.RawUnion

namespace Q5Bounds.Frontend.SetProof
open LaverWA0
open CodeInduction CodeInduction.ForcedFinish
open Source (Deduction)

theorem unionAtSetup :
    Deduction start (Line.read (PureZFCore.sentence .union) Fin.elim0) 32768 14259 :=
  Source.Forcing.Realize.Critical.Local.Vacant.closedAtSetup (p:=PureZFCore.sentence .union)
    RawUnion.ground

def withUnion (Ω : List (HF.Formula 1)) : List (HF.Formula 1) :=
  closedAtInput (PureZFCore.sentence .union) :: Ω

theorem Background.withUnion {Ω : List (HF.Formula 1)} (h : Background Ω) :
    Background (SetProof.withUnion Ω) :=
  h.consClosed unionAtSetup (by decide) (by decide)

theorem unionInput (Ω : List (HF.Formula 1)) :
    closedAtInput (PureZFCore.sentence .union) ∈ withUnion Ω :=
  List.mem_cons_self

end Q5Bounds.Frontend.SetProof
end
