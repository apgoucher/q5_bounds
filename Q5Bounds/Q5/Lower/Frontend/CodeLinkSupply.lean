import Q5Bounds.Q5.Lower.Frontend.CodeLinkPack
import Q5Bounds.Q5.Lower.Frontend.CodeLinkScope
import Q5Bounds.Q5.Lower.Frontend.CodeLinkCost

/-! # Converting a set-theoretic witness block to the forcing packet -/
noncomputable section
namespace Q5Bounds.Frontend.CodeInduction.ForcedFinish.Link
open Q5Bounds.Q5.Lower
open LaverWA0 YesMetaZFC.Logic YesMetaZFC.Logic.FirstOrder
open CutoffCompactness ScopeCalculus MoveLive
open RawAccessibleNames (guard)
open Source (Deduction)
open Line (read)
open SetArithmetic (two)
open private transDepth from Q5Bounds.Q5.Lower.Frontend.CodeLinkInputs
open private Line.Gen.wkGuard from Q5Bounds.Q5.Lower.Frontend.CodeLineGen

private theorem slim {p q r l : Form Env} (s : l = p.conj (q.conj r))
    (a : formulaRank p ≤ 4096) (b : formulaRank q ≤ 4096) (c : formulaRank r ≤ 3058) :
    formulaRank l + 2 ≤ 2^255 := by
  subst l
  simp only [formulaRank]
  omega

theorem cap255 : formulaRank links + 2 ≤ 2^255 := by
  have a : formulaRank (read Line.Ground.reflF (two (η 1) (η 2))) ≤ 4096 :=
    (Line.read_rank _ _).trans (by decide +kernel)
  have b : formulaRank (read Leaf.transF (two (η 1) (η 2))) ≤ 4096 :=
    (Line.read_rank _ _).trans ((Nat.add_le_add_left
      (Nat.mul_le_mul_left 4 transDepth) 18).trans (by decide))
  exact slim rfl a b data_rank

private def liftRef {F : Ctx} {Γ : Assumptions F} {p : Form F} (h : Ref Γ p) :
    Ref (liftHyps .raw Γ) (p.weakenFree Kind.raw) := by
  induction h with
  | here => exact .here
  | there _ ih => exact .there ih

private def guarded {F : Ctx} (Γ : Assumptions F) :
    (n : Nat) → (i : Fin n) → Ref (guardedScope Γ n)
      (guard (.fvar (GraphKit.before F (ScopeTransfer.slot n i))))
  | 0, i => Fin.elim0 i
  | n+1, i => by
    refine Fin.cases ?_ (fun j => ?_) i
    · exact .here
    · have h := liftRef (guarded Γ n j)
      rw [Line.Gen.wkGuard] at h
      exact .there h

/-- There is no free guard premise on the four field references. -/
theorem install (a b i j s t c q : Form Env)
    (shape : q = full a b i j s t c (guard (field 0)) (guard (field 8))
      (guard (field 9)) (guard (field 10))) (cap : formulaRank q ≤ 2^255) :
    Deduction (guardedEx base 11 (bare a b i j s t c) :: start)
      (Telescope.witnesses base fields q) (2^256) 288 := by
  subst q
  have useFields := addGuards (guarded start 11 0) (guarded start 11 8)
    (guarded start 11 9) (guarded start 11 10) cap
  have bound {m : Nat} (h : m ≤ 2^255) : m + 20 + 8*11 ≤ 2^256 := by omega
  exact moveBlock 11 _ _ (by decide) (bound (bareRank cap)) (bound cap)
    (useFields.enlarge (by decide) le_rfl)

end Q5Bounds.Frontend.CodeInduction.ForcedFinish.Link
end
