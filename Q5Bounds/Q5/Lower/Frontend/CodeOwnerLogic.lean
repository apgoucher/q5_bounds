import Q5Bounds.Q5.Lower.Frontend.CodeLocalIssue

/-! # A bound and a class law determine the membership of a declared owner -/
namespace Q5Bounds.Frontend.Source.Forcing.Realize.Critical.Local.Owner
open Q5Bounds.Q5 Q5Bounds.Q5.Lower GraphKit
open LaverWA0 YesMetaZFC.Logic YesMetaZFC.Logic.FirstOrder
open CutoffCompactness ScopeCalculus MoveLive
open Uniform (inputScope)
open Proof

variable {G : Ctx} {Γ : Assumptions G} {M P T A B X : Form G}

private def compare (issued : Proof Γ (M.iff (B.conj X)))
    (cl : Proof Γ (X.iff (A.conj P))) (higher : Proof Γ T)
    (chain : Proof Γ (A.imp (T.imp B))) : Proof Γ (M.iff (A.conj P)) := by
  refine .iffI (.intro ?_) (.intro ?_)
  · exact (cl.forward.weaken _).mp (((issued.forward.weaken _).mp (.hyp .here)).right)
  · exact (issued.backward.weaken _).mp (.andI
      (((chain.weaken _).mp (Proof.left (.hyp .here))).mp (higher.weaken _))
      ((cl.backward.weaken _).mp (.hyp .here)))

private theorem dist (a b c : Nat) : max a b + c = max (a+c) (b+c) := by omega

set_option maxHeartbeats 500000 in
theorem compareCost
    (issued : Deduction Γ (M.iff (B.conj X)) 5961 120)
    (cl : Deduction Γ (X.iff (A.conj P)) 5961 120)
    (higher : Deduction Γ T 5961 120)
    (chain : Deduction Γ (A.imp (T.imp B)) 5961 120)
    (m : formulaRank M ≤ 100) (b : formulaRank B ≤ 100)
    (x : formulaRank X ≤ 100) (a : formulaRank A ≤ 100) (p : formulaRank P ≤ 100) :
    Deduction Γ (M.iff (A.conj P)) 5961 132 := by
  obtain ⟨u,ur,uh⟩ := issued
  obtain ⟨v,vr,vh⟩ := cl
  obtain ⟨w,wr,wh⟩ := higher
  obtain ⟨z,zr,zh⟩ := chain
  refine ⟨compare u v w z,?_,?_⟩
  · simp only [compare,rank_iffI,rank_andI,rank_forward,rank_backward,rank_left,
      rank_right,Proof.rank,formulaRank,dist,max_le_iff]
    repeat' apply And.intro
    all_goals omega
  · simp only [compare,height_iffI,height_andI,height_forward,height_backward,
      height_left,height_right,height]
    omega

variable {r h : Nat} {D E : Pred G}

theorem opened (p : Deduction Γ (D.forallFreeTop Kind.raw) r h) :
    Deduction (liftHyps .raw Γ) D (max r (formulaRank D + 3)) (h+2) := by
  obtain ⟨u,ru,hu⟩ := p
  refine ⟨(u.lift .raw).allEHere,?_,?_⟩
  · erw [rank_allEHere,rank_lift]
    exact max_le_max ru le_rfl
  · erw [height_allEHere,height_lift]
    omega

theorem replaceBody (d : Deduction Γ (D.existsFreeTop Kind.raw) 5961 136)
    (f : Deduction (D :: liftHyps .raw Γ) E 5961 133)
    (kd : formulaRank D ≤ 100) (ke : formulaRank E ≤ 100) :
    Deduction Γ (E.existsFreeTop Kind.raw) 5961 140 := by
  obtain ⟨u,ru,hu⟩ := d
  obtain ⟨v,rv,hv⟩ := f
  refine ⟨u.exE v.exIHere,?_,?_⟩
  · erw [rank_exE,rank_exIHere,formulaRank_ex]
    simp only [sortRank]
    omega
  · erw [height_exE,height_exIHere]
    omega

theorem byClass {q : Form G}
    (d : Deduction (classLaw D :: liftHyps .cls Γ) (q.weakenFree Kind.cls) 5961 140)
    (kd : formulaRank D ≤ 100) (kq : formulaRank q ≤ 2520)
    (f : G.length ≤ 20) (h : Γ.length ≤ 20) :
    Deduction Γ q 5961 144 := by
  obtain ⟨u,ru,hu⟩ := d
  refine ⟨Proof.classCase D u,?_,?_⟩
  · apply (rank_classCase u).trans
    omega
  · rw [height_classCase]
    omega

end Q5Bounds.Frontend.Source.Forcing.Realize.Critical.Local.Owner
