import Q5Bounds.Q5.Lower.Frontend.CodeGuardOutput
import Q5Bounds.Q5.Lower.Frontend.CodeForceImpIntro

/-! # Moving one guarded set witness into the raw existential telescope -/
noncomputable section
namespace Q5Bounds.Frontend.CodeInduction.ForcedFinish.Link
open LaverWA0 YesMetaZFC.Logic YesMetaZFC.Logic.FirstOrder
open CutoffCompactness ScopeCalculus MoveLive
open Source (Deduction)
open RawAccessibleNames (guard)
open Proof
variable {F : Ctx} {Γ : Assumptions F} {d k : Nat}

def quantified (p : Form (.raw :: F)) : Form F :=
  (((guard top).imp (p.imp .falsum)).forallFreeTop Kind.raw).imp .falsum

private theorem oppose {p : Form F} (h : Deduction Γ p k d) (a : Ref Γ p.neg) :
    Deduction Γ .falsum (max k (formulaRank p+8)) (d+2) := by
  obtain ⟨r,u,v⟩ := h
  refine ⟨.contradiction r (.hyp a),?_,?_⟩
  · simp only [Proof.rank_contradiction,Proof.rank,formulaRank]; omega
  · simp only [Proof.height_contradiction,Proof.height]; omega

private theorem finish {p q : Form F}
    (x : Deduction (q.neg :: Γ) p k d) :
    Deduction (p.imp .falsum :: Γ) q
      (max k (max (formulaRank p) (formulaRank q)+12)) (d+10) := by
  obtain ⟨r,u,v⟩ := x
  let t : Proof (q.neg :: p.imp .falsum :: Γ) .falsum :=
    .mp (.hyp (.there .here)) (((Proof.intro r).weaken _).weaken _ |>.mp (.hyp .here))
  refine ⟨.byContradiction t,?_,?_⟩
  · simp only [Proof.byContradiction,Proof.falseE,t,Proof.rank,formulaRank]
    omega
  · simp only [Proof.byContradiction,Proof.falseE,t,Proof.height]
    omega

private theorem cap_guard (x : Raw F) : formulaRank (guard x) = 11 := rfl

private theorem price {p q : Form (.raw :: F)} {a : Form F}
    (hp : formulaRank p + 20 ≤ k) (hq : formulaRank q + 20 ≤ k) (low : 50 ≤ k)
    (b : Proof (p :: guard top :: liftHyps .raw Γ) q)
    (br : b.rank ≤ k) (bh : b.height ≤ d)
    (u : a = q.existsFreeTop Kind.raw) :
    Deduction (quantified p :: Γ) a k (d+24) := by
  subst a
  let e : Form F := q.existsFreeTop Kind.raw
  let no : Form (.raw :: F) := (e.weakenFree Kind.raw).neg
  have step : Deduction (p :: guard top :: liftHyps .raw Γ) (e.weakenFree Kind.raw) k (d+1) :=
    ⟨b.exIHere,by rw [rank_exIHere]; change max _ (max 0 _ + 2) ≤ _; omega,
      by rw [height_exIHere]; omega⟩
  have y := (((step.intro.intro.weaken no).weaken (guard top)).weaken p).mp
      (Deduction.hyp (.there .here)) |>.mp (Deduction.hyp .here)
  have z := oppose y (.there (.there .here))
  have n := Deduction.allI (s := Kind.raw) (Γ := e.neg :: Γ) z.intro.intro
  apply (finish n).enlarge
  · simp only [e,formulaRank_weaken,formulaRank_ex,formulaRank_all,formulaRank,
      Nat.zero_max,cap_guard,show sortRank Kind.raw = 0 from rfl]
    omega
  · simp only [Nat.zero_max]; omega

end Q5Bounds.Frontend.CodeInduction.ForcedFinish.Link
end
