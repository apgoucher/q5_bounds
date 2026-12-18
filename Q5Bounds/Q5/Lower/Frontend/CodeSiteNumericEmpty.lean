import Q5Bounds.Q5.Lower.Frontend.CodeSiteNumericEmptyBase

/-! # The empty table meets all seventeen numerical tests -/
noncomputable section
namespace Q5Bounds.Frontend.SetProof.Prepared.Comparison.Root.Proof.Scan
open Q5Bounds.Q5.Lower
open LaverWA0 VonNeumannArithmetic CodeInduction
open SetArithmetic (rename)
open GraphKit (depth depth_rename)
open Strong (Pf K get ap extra carry pad)
open Row.Rejection.Trail (Fits done)
variable {n : Nat} {Γ : List (HF.Formula n)} {W : Fin n}

namespace Blank

private theorem head : Blank 0 headLaw := by
  refine block (k:=6) ?_
  exact imp (imp (imp (row 0 (by decide) _ _ _ _ _)))

private theorem zero : Blank 0 zeroLaw := by
  refine block (k:=5) ?_
  exact imp (imp (imp (row 0 (by decide) _ _ _ _ _)))

private theorem constant (v : Bool) : Blank 0 (constLaw v) := by
  refine block (k:=6) ?_
  exact imp (imp (imp (imp (row 1 (by decide) _ _ _ _ _))))

private theorem tail : Blank 0 tailLaw := by
  refine block (k:=10) ?_
  exact imp (imp (imp (imp (imp (imp (row 0 (by decide) _ _ _ _ _))))))

private theorem next : Blank 0 nextLaw := by
  refine block (k:=9) ?_
  exact imp (imp (imp (imp (imp (imp (row 0 (by decide) _ _ _ _ _))))))

private theorem neg : Blank 0 negLaw := by
  refine block (k:=6) ?_
  exact imp (imp (imp (row 1 (by decide) _ _ _ _ _)))

private theorem gate (v : GateKind) : Blank 0 v.rowLaw := by
  refine block (k:=8) ?_
  exact imp (imp (imp (imp (row 1 (by decide) _ _ _ _ _))))

private theorem add : Blank 0 Rest.addLaw := by
  refine block (k:=10) ?_
  unfold Rest.addBody
  refine guards _ ?_
  exact row 0 (by decide) _ _ _ _ _

private theorem mul : Blank 0 Rest.mulLaw := by
  refine block (k:=11) ?_
  unfold Rest.mulBody
  refine guards _ ?_
  exact row 0 (by decide) _ _ _ _ _

private theorem eq : Blank 0 Rest.eqLaw := by
  refine block (k:=10) ?_
  unfold Rest.eqBody
  refine guards _ ?_
  exact row 1 (by decide) _ _ _ _ _

private theorem lt : Blank 0 Rest.ltLaw := by
  refine block (k:=23) ?_
  unfold Rest.ltBody
  refine guards _ ?_
  exact row 1 (by decide) _ _ _ _ _

private theorem some : Blank 0 Rest.someLaw := by
  refine block (k:=28) ?_
  unfold Rest.someBody
  refine guards _ ?_
  exact row 1 (by decide) _ _ _ _ _

private theorem allRows : Blank 0 Rest.allLaw := by
  refine block (k:=29) ?_
  unfold Rest.allBody
  refine guards _ ?_
  exact row 1 (by decide) _ _ _ _ _

theorem seventeen : Blank 0 (combined Rest.rest) := by
  have first : Blank 0 basic := (head.and zero).and ((constant true).and (constant false))
  have last : Blank 0 Rest.rest :=
    add.and (mul.and (eq.and (lt.and (some.and (allRows.and truth)))))
  exact first.and (tail.and (next.and (neg.and ((gate .both).and ((gate .either).and
    ((gate .arrow).and ((gate .iff).and last)))))))

end Blank

private theorem sizeOfLaws : depth (combined Rest.rest) ≤ 1000 :=
  combinedSize (Rest.small.trans (by decide))

attribute [local irreducible] combined Rest.rest

theorem acceptEmpty (e : Pf Γ (empty W) 24) :
    Pf Γ (accepts (combined Rest.rest) W) 40024 := by
  have z : Pf (empty W :: Γ) (empty W) 0 := get List.mem_cons_self
  have out := Blank.seventeen.run (fun _ => W) z
  exact (pad (out (by rw [depth_rename]; exact sizeOfLaws.trans (by decide)))
    (show _ ≤ 40000 by have := sizeOfLaws; omega)).inlineProof e

/-- Zero bounds every address in the zero table by the identity implication. -/
theorem finiteEmpty (nw : Pf Γ (number W) 512) : Pf Γ (finite W) 600 := by
  let Θ := number W :: Γ
  let H := HF.Formula.mem 0 W.succ
  have i : Pf (H :: number 0 :: Θ.map (rename Fin.succ)) H 0 := get List.mem_cons_self
  have s : Pf Θ (contains W W) 8 := (done i).imp.imp.all (of_decide_eq_true rfl)
  have v := finiteIntro (AddSeed.get (Γ:=Θ) List.mem_cons_self) s
  exact pad (v.inlineProof nw) (by decide)

end Q5Bounds.Frontend.SetProof.Prepared.Comparison.Root.Proof.Scan
end
