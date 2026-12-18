import Q5Bounds.Q5.Lower.Frontend.CodeLinkScope

/-! # Cost of reading set-language conjunctions and existential binders -/
noncomputable section
namespace Q5Bounds.Frontend.CodeInduction.ForcedFinish.Link
open LaverWA0 YesMetaZFC.Logic YesMetaZFC.Logic.FirstOrder
open CutoffCompactness ScopeCalculus MoveLive
open Source (Deduction)
open RawAccessibleNames (guard)
open Proof
variable {F : Ctx} {Γ : Assumptions F} {d k i j : Nat} {p q u v : Form F}

def both (p q : Form F) := (p.imp (q.imp .falsum)).imp .falsum

structure Convert (p q : Form F) (i : Nat) : Prop where
  lower : formulaRank q ≤ formulaRank p
  upper : formulaRank p ≤ formulaRank q + 8*i
  run : ∀ {Γ : Assumptions F} {k d : Nat}, formulaRank p + 16 ≤ k →
    Deduction Γ p k d → Deduction Γ q k (d+12*i)

namespace Convert
theorem same (p : Form F) : Convert p p 0 :=
  ⟨le_rfl,le_rfl,fun _ a => a⟩

private theorem get (rank : formulaRank (both p q) + 16 ≤ k)
    (a : Deduction Γ (both p q) k d) :
    Deduction Γ p k (d+8) ∧ Deduction Γ q k (d+8) := by
  unfold both at a
  obtain ⟨t,tr,th⟩ := a
  simp only [both,formulaRank] at rank
  constructor
  · refine ⟨.byContradiction ((t.weaken p.neg).mp (.intro (.intro
      (.contradiction (.hyp (.there .here)) (.hyp (.there (.there .here))))))),?_,?_⟩
    · simp only [Proof.byContradiction,Proof.falseE,Proof.rank,Proof.rank_contradiction,formulaRank]
      omega
    · simp only [Proof.byContradiction,Proof.falseE,Proof.height,Proof.height_contradiction]
      omega
  · refine ⟨.byContradiction ((t.weaken q.neg).mp (.intro (.intro
      (.contradiction (.hyp .here) (.hyp (.there (.there .here))))))),?_,?_⟩
    · simp only [Proof.byContradiction,Proof.falseE,Proof.rank,Proof.rank_contradiction,formulaRank]
      omega
    · simp only [Proof.byContradiction,Proof.falseE,Proof.height,Proof.height_contradiction]
      omega

theorem join (a : Convert p u i) (b : Convert q v j) :
    Convert (both p q) (u.conj v) (i+j+1) := by
  obtain ⟨l,r,h⟩ := a
  obtain ⟨m,s,g⟩ := b
  refine ⟨?_,?_,?_⟩
  · simp only [both,formulaRank]; omega
  · simp only [both,formulaRank]; omega
  · intro Γ k d room src
    obtain ⟨x,y⟩ := get room src
    simp only [both,formulaRank] at room
    exact ((h (by omega) x).andI (g (by omega) y)).enlarge
      (by simp only [formulaRank]; omega) (by omega)

private theorem guardRank (x : Raw F) : formulaRank (guard x) = 11 := rfl

theorem binder {a b : Form (.raw :: F)} (c : Convert a b i) :
    Convert (quantified a) (quantified b) (i+1) := by
  obtain ⟨l,r,h⟩ := c
  refine ⟨?_,?_,?_⟩
  · simp only [quantified,formulaRank,formulaRank_all,guardRank]; omega
  · simp only [quantified,formulaRank,formulaRank_all,guardRank]; omega
  · intro Γ k d room src
    simp only [quantified,formulaRank,formulaRank_all,guardRank] at room
    let B : Form (.raw :: F) := (guard top).imp (b.imp .falsum)
    let Δ := B.forallFreeTop Kind.raw :: Γ
    let Θ := a :: guard top :: liftHyps Kind.raw Δ
    obtain ⟨t,tr,th⟩ := h (Γ:=Θ) (k:=k) (d:=0) (by omega)
      ((Deduction.hyp .here).enlarge (Nat.zero_le _) le_rfl)
    unfold quantified at src ⊢
    obtain ⟨x,xr,xh⟩ := src
    let z : Proof Θ B := Proof.allEHere (p:=B) (.hyp (.there (.there .here)))
    let n : Proof Δ (((guard top).imp (a.imp .falsum)).forallFreeTop Kind.raw) :=
      .allI (.intro (.intro ((z.mp (.hyp (.there .here))).mp t)))
    refine ⟨.intro ((x.weaken _).mp n),?_,?_⟩
    · simp only [n,z,B,Proof.rank,Proof.rank_allEHere,formulaRank_all,formulaRank,guardRank]
      omega
    · simp only [n,z,Proof.height,Proof.height_allEHere]
      omega

end Convert
end Q5Bounds.Frontend.CodeInduction.ForcedFinish.Link
end
