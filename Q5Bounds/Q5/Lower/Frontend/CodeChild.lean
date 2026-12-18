import Q5Bounds.Q5.Lower.Frontend.CodeInduction
import Q5Bounds.Q5.Lower.Frontend.Costed

/-! # Looking up the induction hypothesis for a smaller number

The numerical membership law in the graph context applies to arbitrary
number variables, including indices supplied inside quantifiers.
-/
namespace Q5Bounds.Frontend.CodeInduction
open Q5Bounds.Q5 Q5Bounds.Q5.Lower
open LaverWA0 YesMetaZFC.Logic YesMetaZFC.Logic.FirstOrder
open CutoffCompactness ScopeCalculus MoveLive
open Source (Deduction)
open Proof
open RawAccessibleNames (guard)
variable {F : Ctx} {Γ : Assumptions F} {k : Nat}

open RawEventualStage (numeralLaw)

abbrev number (i : Variable F Kind.num) : Expr F .num := .fvar i
abbrev name (i : Variable F Kind.num) := nu (number i)

/-- The same fixed script works on the model's own numbers. The proof
of the inequality can itself have been computed in this branch. -/
theorem descend {d : Nat} (i j : Variable F Kind.num) (N : Ref Γ (numeralLaw F))
    (lt : Deduction Γ (numLess (number i) (number j)) k d) :
    Deduction Γ (member (name i) (name j)) (max k 7) (d+5) := by
  have spec : Deduction Γ ((member (name i) (name j)).iff
      (numeralMembers (name i) (number j))) 7 2 :=
    ((Deduction.hyp N).allEBound (name i)).allEBound (number j)
  have refl : Deduction Γ (.equal (name i) (name i)) 0 0 :=
    ⟨.eqRefl _,le_rfl,le_rfl⟩
  have witness : Deduction Γ (numeralMembers (name i) (number j))
      (max (max k 4) 2) (max d 1 + 1 + 1) :=
    Deduction.exIBound _ (number i) (refl.andI lt)
  have h : Deduction Γ (member (name i) (name j))
      (max (max (max k 4) 2) 7) (max (max d 1 + 1 + 1) 3 + 1) :=
    spec.backward.mp witness
  exact h.enlarge (by omega) (by omega)

/-- One common interface for the recursive calls of the verifier.
The caller can carry arbitrary parameters under the quantifier. -/
def below (x : Variable F Kind.raw) (p : Form (.raw :: F)) : Form F :=
  ((member top (.fvar (.there x))).imp p).forallFreeTop Kind.raw

theorem smaller {p : Form (.raw :: F)} (hp : formulaRank p ≤ k)
    (i j : Variable F Kind.num) (x : Variable F Kind.raw)
    (N : Ref Γ (numeralLaw F))
    (lt : Ref Γ (numLess (number i) (number j)))
    (eq : Ref Γ (.equal (name j) (.fvar x)))
    (ih : Ref Γ (below x p)) :
    Deduction Γ (p.instantiateFreeTop (name i)) (k+16) 16 := by
  have edge : Deduction Γ (member (name i) (.fvar x)) 7 6 :=
    (Deduction.hyp eq).eqSubstBound
      (.rel .member (.cons (nu (.fvar i)) (.cons (.bvar .here) .nil)))
      (descend i j N (.hyp lt))
  let r := (member top (.fvar (.there x))).imp p
  have use : Deduction Γ ((member (name i) (.fvar x)).imp (p.instantiateFreeTop (name i)))
      (max 0 (formulaRank r + 3)) 1 :=
    Deduction.allE (b := r) (.hyp ih) (name i)
  apply (use.mp edge).enlarge
  · simp only [r,member,formulaRank]
    omega
  · decide

private theorem inherited (j : Variable F Kind.num) (g : Ref Γ (guard (name j))) :
    Deduction Γ ((guard (name j)).conj ((children (H F)).instantiateFreeTop (name j)))
      (48 + 2 * F.length + 64) (48 + 2 * F.length + Γ.length + 66) := by
  let P := children (H F)
  have step : Deduction (scope Γ P) P 48 48 :=
    ((childGuards (Γ := Γ) P (k := 16) (by change 15 ≤ 16; decide)).weaken (H F)).enlarge
      le_rfl (by decide)
  have all := strong P (k := 48) (by change 15 ≤ 48; decide) step
  have a := Deduction.allE (b := (H F).imp (node P)) all (name j)
  apply (Deduction.mp (p := (H F).instantiateFreeTop (name j))
      (q := (node P).instantiateFreeTop (name j)) a (.hyp g)).enlarge
  · change max 0 (max _ (17 + 3)) ≤ _
    omega
  · omega

set_option maxHeartbeats 450000 in
/-- Downward closure of the hereditary numerical cut. This proof uses
the membership law and class comprehension, with no change to the
kernel's arithmetic induction scheme. -/
theorem cutDown {d : Nat} (i j : Variable F Kind.num) (N : Ref Γ (numeralLaw F))
    (g : Ref Γ (guard (name j)))
    (lt : Deduction Γ (numLess (number i) (number j)) k d) :
    Deduction Γ (guard (name i)) (max k (2 * F.length + 120))
      (max (d+6) (2 * F.length + Γ.length + 120)) := by
  have b := inherited j g
  let q := (member top (name (F := .raw :: F) (.there j))).imp (H F)
  have c := Deduction.allE (b := q) b.right (name i)
  apply (Deduction.mp (p := member (name i) (name j)) (q := guard (name i)) c
    (descend i j N lt)).enlarge
  · have sub : formulaRank ((children (H F)).instantiateFreeTop (name j)) =
        formulaRank (children (H F)) := formulaRank_subst _ _
    simp only [q,formulaRank,sub,rank_children,member]
    simp only [H,rank_guard]
    omega
  · omega

end Q5Bounds.Frontend.CodeInduction
