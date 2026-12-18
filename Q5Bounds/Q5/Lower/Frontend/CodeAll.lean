import Q5Bounds.Q5.Lower.Frontend.CodeNumbers
import Q5Bounds.Q5.Lower.Frontend.CodeChild

namespace Q5Bounds.Frontend.CodeInduction
open Q5Bounds.Q5 Q5Bounds.Q5.Lower
open LaverWA0 YesMetaZFC.Logic YesMetaZFC.Logic.FirstOrder
open CutoffCompactness ScopeCalculus MoveLive
open Source (Deduction)
open Proof
open RawAccessibleNames (guard)
open RawEventualStage (numeralLaw)

variable {F : Ctx} {Γ : Assumptions F} {k d : Nat}

namespace Numeric
variable {P : Pred F}

def valid (P : Pred F) : Form F :=
  ((guard (name .here)).imp P).forallFreeTop Kind.num

abbrev hypotheses (Γ : Assumptions F) (P : Pred F) :=
  previous P :: guard (name .here) :: liftHyps .num Γ

theorem valid_rank (P : Pred F) : formulaRank (valid P) ≤ formulaRank P + 14 := by
  simp only [valid,formulaRank_all,formulaRank,rank_guard]
  omega

private noncomputable def shift {p : Form F} (s : Kind) (a : Ref Γ p) :
    Ref (liftHyps s Γ) (p.weakenFree s) := by
  induction a with
  | here => exact .here
  | there _ ih => exact .there ih

private theorem closeStep (hp : formulaRank P ≤ k)
    (body : Deduction (hypotheses Γ P) P k k) :
    Deduction Γ (step P) (k+20) (k+20) := by
  apply (Deduction.allI (Deduction.intro (Deduction.intro body))).enlarge
  · have h : formulaRank (previous P) ≤ k+4 := by
      rw [previous,formulaRank_all,formulaRank,keep_rank]
      change max 0 (formulaRank P + 1) + 1 + 2 ≤ _
      omega
    simp only [formulaRank,rank_guard]
    omega
  · omega

theorem allIndices (hp : formulaRank P ≤ k)
    (N : Ref Γ (numeralLaw F)) (body : Deduction (hypotheses Γ P) P k k) :
    Deduction Γ (valid P) (k+2*F.length+164) (k+2*F.length+Γ.length+164) := by
  let Δ := guard (name (F:=.num :: F) .here) :: liftHyps .num Γ
  have N' : Ref Δ (numeralLaw _) := .there (shift .num N)
  have s := (closeStep hp body).lift .num
  rw [weaken_step] at s
  have t : Deduction Δ (step (keep .num P)) (k+22) (k+22) :=
    (s.weaken _).enlarge (by omega) le_rfl
  have h : formulaRank (keep .num P) ≤ k+22 := by rw [keep_rank]; omega
  have result := applyAt (keep .num P) h N' t .here .here
  rw [keep_cancel] at result
  have len : Δ.length = Γ.length+1 := by simp [Δ,liftHyps]
  apply (Deduction.allI (Deduction.intro result)).enlarge
  · simp only [formulaRank,rank_guard,List.length_cons]
    omega
  · rw [len,List.length_cons]
    omega

def upTo (i j : Variable F Kind.num) : Form F :=
  (numLess (number i) (number j)).disj (.equal (number j) (number i))

/-- The root code can coincide with the request. Only an actual descent
uses downward closure of the numerical cut. -/
theorem guardedRoot (i j : Variable F Kind.num)
    (N : Ref Γ (numeralLaw F)) (g : Ref Γ (guard (name j)))
    (h : Deduction Γ (upTo i j) k d) :
    Deduction Γ (guard (name i)) (max k (2*F.length+128))
      (max (d+1) (2*F.length+Γ.length+128)) := by
  let l := numLess (number i) (number j)
  let e := Formula.equal (number j) (number i)
  have a := cutDown (Γ := l :: Γ) i j (.there N) (.there g) (Deduction.hyp .here)
  have b : Deduction (e :: Γ) (guard (name i)) 15 2 :=
    (Deduction.hyp (p := e) .here).eqSubstBound (guard (name (F := .num :: F) .here)).abstractFreeTop
      (.hyp (.there g))
  change Deduction Γ (l.disj e) k d at h
  obtain ⟨t,hr,ht⟩ := h
  obtain ⟨u,ur,ut⟩ := a
  obtain ⟨v,vr,vt⟩ := b
  refine ⟨t.orE u v,?_,?_⟩
  · have hrank : formulaRank l = 0 := rfl
    have erank : formulaRank e = 0 := rfl
    simp only [orE,Proof.rank,formulaRank,rank_guard,hrank,erank]
    omega
  · simp only [orE,height]
    rw [List.length_cons] at ut
    omega

end Numeric
end Q5Bounds.Frontend.CodeInduction
