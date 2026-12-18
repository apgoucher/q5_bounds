import Q5Bounds.Q5.Lower.Frontend.CodeRankIssue
import Q5Bounds.Q5.Lower.Frontend.CodeQuotient

/-! # Declaring the literal grandchildren of a guarded raw name -/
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
abbrev Idx (F : Ctx) := Variable F Kind.raw
variable {F : Ctx} {Γ : Assumptions F} {k d : Nat}
  {x y z a b t w : Idx F}

abbrev up (x : Idx F) : Idx (.raw :: F) := .there x
abbrev lower (t a : Idx F) := ScopeCalculus.below (nm t) (nm a)
abbrev path (t a : Idx F) : Form F :=
  ((lit .here (up a)).conj (lit (up t) .here)).existsFreeTop Kind.raw
abbrev point (a b t : Idx F) :=
  (lit t b).iff ((lower t b).conj (path t a))
abbrev law (a b : Idx F) : Form F :=
  (lower a b).conj ((point (up a) (up b) .here).forallFreeTop Kind.raw)

abbrev owner : Form B := law (.there .here) .here
abbrev test : Form (.raw :: S) := path .here (.there .here)
abbrev classTest : Form D := classLaw test
abbrev classified := classTest :: liftHyps .cls Local.RankStep.base
abbrev opened := Local.RankStep.issued :: liftHyps .raw classified
abbrev check := liftHyps .raw opened
abbrev src : Idx T := .there (.there .here)
abbrev issuedAt : Form T := law src .here

private theorem declared : Deduction opened Local.RankStep.issued 0 0 := .hyp .here

private theorem classAt :
    Deduction check (Local.RankStep.elemX.iff (path .here (up src))) 100 4 := by
  have d : Deduction classified classTest 0 0 := .hyp .here
  have u := (d.lift .raw).weaken Local.RankStep.issued
  change Deduction opened ((Local.RankStep.elemX.iff
    (path .here (up src))).forallFreeTop Kind.raw) _ _ at u
  apply (Local.Owner.opened u).enlarge <;> decide +kernel

private abbrev localPoint : Form (.raw :: T) :=
  (Local.RankStep.child D).iff ((Local.RankStep.mark D).conj (path .here (up src)))

private theorem state : Deduction check localPoint 100 14 := by
  have out : Deduction check Local.RankStep.ownerLaw 100 3 := by
    apply (Local.Owner.opened declared.right).enlarge <;> decide +kernel
  obtain ⟨h,hr,hh⟩ := out
  obtain ⟨l,lr,lh⟩ := classAt
  let d : Proof check localPoint := by
    refine .iffI (.intro ?_) (.intro ?_)
    · have p := (h.forward.weaken (Local.RankStep.child D)).mp (.hyp .here)
      exact p.left.andI ((l.forward.weaken _).mp p.right)
    · refine (h.backward.weaken _).mp (.andI ?_ ?_)
      · exact Proof.left (.hyp .here)
      · exact (l.backward.weaken _).mp (Proof.right (.hyp .here))
  refine ⟨d,?_,?_⟩
  · simp only [d,rank_iffI,rank_andI,rank_left,rank_right,rank_forward,
      rank_backward,Proof.rank,max_le_iff]
    repeat' apply And.intro
    all_goals first | assumption | decide +kernel
  · simp only [d,height_iffI,height_andI,height_left,height_right,
      height_forward,height_backward,height]
    omega

private theorem result : Deduction opened issuedAt 100 16 := by
  apply (declared.left.andI state.allI).enlarge <;> decide +kernel

theorem obtainOwner : Deduction Local.RankStep.base (owner.existsFreeTop Kind.raw) 5961 144 := by
  apply Local.Owner.byClass (D:=test)
  · change Deduction classified (issuedAt.existsFreeTop Kind.raw) _ _
    obtain ⟨d,dr,dh⟩ := Local.RankStep.issue.weaken classTest
    obtain ⟨u,ur,uh⟩ := result
    refine ⟨d.exE u.exIHere,?_,?_⟩
    · erw [rank_exE,rank_exIHere]
      simp only [max_le_iff]
      repeat' apply And.intro
      all_goals first | assumption | decide +kernel | exact ur.trans (by decide : 100 ≤ 5961)
    · erw [height_exE,height_exIHere]
      omega
  all_goals decide +kernel

theorem lawAt (h : Ref Γ (law a b)) (t : Idx F) : Deduction Γ (point a b t) 100 2 := by
  have p : Deduction Γ (law a b) 0 0 := .hyp h
  apply (p.right.allE (nm t)).enlarge <;> exact of_decide_eq_true rfl

theorem takePath (h : Ref Γ (law a b)) (m : Deduction Γ (lit t b) 100 1) :
    Deduction Γ (path t a) 100 5 := by
  obtain ⟨l,lr,lh⟩ := lawAt h t
  obtain ⟨u,ur,uh⟩ := m
  refine ⟨(l.forward.mp u).right,?_,?_⟩
  · rw [rank_right,Proof.rank,rank_forward]
    simp only [max_le_iff]
    repeat' apply And.intro
    all_goals first | assumption | exact of_decide_eq_true rfl
  · rw [height_right,height,height_forward]
    omega

theorem childGuard (small : F.length ≤ 20) (short : Γ.length ≤ 20)
    (g : Deduction Γ (guard (nm a)) 100 d)
    (m : Deduction Γ (lit w a) 100 1) :
    Deduction Γ (guard (nm w)) 100 (max d 63 + 3) := by
  have ind := Local.RankStep.hereditaryChildren (F:=F) (Γ:=Γ) small short
  unfold hereditary at ind
  have h : Deduction Γ (((lit .here (up a)).imp (guard top)).forallFreeTop Kind.raw)
      100 (max d 63+1) := by
    apply ((ind.allE (nm a)).mp g).enlarge (of_decide_eq_true rfl) le_rfl
  apply ((h.allE (nm w)).mp m).enlarge (of_decide_eq_true rfl)
  omega

abbrev withSource := guard top :: Local.RankStep.base
abbrev scope := owner :: liftHyps .raw withSource

theorem ownerGuard : Deduction scope (guard top) 100 82 := by
  let u : Idx B := .there .here
  let Δ := lit .here (up (.here : Idx B)) :: liftHyps .raw scope
  let P := (lit .here (up (up u))).conj (lit (up .here) .here)
  let Ξ := P :: liftHyps .raw Δ
  have a : Deduction Δ (path .here (up u)) 100 5 :=
    takePath (a:=up u) (b:=up .here) (t:=.here) (.there .here) ((Deduction.hyp .here).enlarge (by decide) (by decide))
  have t : Deduction Ξ P 0 0 := .hyp .here
  have g : Deduction Ξ (guard (nm (up (up u)))) 100 0 :=
    (Deduction.hyp (.there (.there (.there .here)))).enlarge (by decide) le_rfl
  have w := childGuard (w:=.here) (by decide) (by decide) g
    (t.left.enlarge (of_decide_eq_true rfl) le_rfl)
  have z := childGuard (w:=up .here) (by decide) (by decide) w
    (t.right.enlarge (of_decide_eq_true rfl) le_rfl)
  have c : Deduction scope (Local.RankStep.guardedChildren S) 100 80 := by
    apply (a.exE (q:=guard top) z).intro.allI.enlarge <;> decide +kernel
  have r : Deduction (Local.RankStep.guardedChildren S :: scope) (guard top) 100 33 :=
    Local.RankStep.guardI ((Deduction.hyp .here).enlarge (by decide) (by decide))
  apply (c.cut r).enlarge <;> decide +kernel

end Q5Bounds.Frontend.SetProof.RawUnion
end
