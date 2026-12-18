import Q5Bounds.Q5.Lower.Frontend.Costed

noncomputable section
namespace Q5Bounds.Frontend.CodeInduction.Finish
open LaverWA0 YesMetaZFC.Logic YesMetaZFC.Logic.FirstOrder
open CutoffCompactness ScopeCalculus MoveLive
open Source (Deduction)
open Proof

variable {F : Ctx} {Γ : Assumptions F} {k d : Nat}

private theorem dist (a b c : Nat) : max a b + c = max (a+c) (b+c) := by omega

private theorem unpack {h l v q : Form F}
    (rh : formulaRank h ≤ k) (rl : formulaRank l ≤ k) (rv : formulaRank v ≤ k)
    (rq : formulaRank q ≤ k)
    (body : Deduction (v :: l :: h :: h.conj (l.conj v) :: Γ) q k d) :
    Deduction (h.conj (l.conj v) :: Γ) q (k+4) (d+8) := by
  let p := h.conj (l.conj v)
  have a := (Deduction.hyp (Γ := p :: Γ) (p := h.conj (l.conj v)) .here).left
  have b := (Deduction.hyp (Γ := h :: p :: Γ) (p := h.conj (l.conj v)) (.there .here)).right.left
  have c := (Deduction.hyp (Γ := l :: h :: p :: Γ) (p := h.conj (l.conj v))
    (.there (.there .here))).right.right
  apply (a.cut (b.cut (c.cut body))).enlarge
  · simp only [formulaRank,dist,max_le_iff]
    repeat' apply And.intro
    all_goals omega
  · omega

end Q5Bounds.Frontend.CodeInduction.Finish
end
