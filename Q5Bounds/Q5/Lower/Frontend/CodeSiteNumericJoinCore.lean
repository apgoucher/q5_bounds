import Q5Bounds.Q5.Lower.Frontend.CodeSiteNumericJoined

/-! # Merging the seven elementary numerical rows

The head, zero and constant tests have table-independent outputs.
In the other three cases the same child code, child address and
arithmetic or Boolean conclusion work in the new table.
-/
noncomputable section
namespace Q5Bounds.Frontend.SetProof.Prepared.Comparison.Root.Proof.Scan
open Q5Bounds.Q5.Lower
open LaverWA0 VonNeumannArithmetic CodeInduction
open SetArithmetic (rename)
open Source.Forcing.Arithmetic.Test (pairF numeralF)
open private Line.rename_and Line.rename_plus Line.rename_ex
  from Q5Bounds.Q5.Lower.Frontend.CodeLineTheory
open private mergeGuards independent from Q5Bounds.Q5.Lower.Frontend.CodeSiteNumericJoined
variable {n m : Nat} {t x a b w : Fin n}

attribute [local irreducible] Merge entryF

private theorem mergeHead : Merge 0 headLaw := by
  refine Merge.block (k:=6) ?_
  let guards : List (Rest.Guard 7) := [.lit 2 0,.pair 2 2 1,.pair 5 4 0]
  change Merge 6 (Rest.guard guards ((entryF 0 6 1 0 3).imp (.eq 3 5)))
  refine mergeGuards guards rfl ?_
  refine Merge.row (by decide : 0 ≤ 1) (by decide) (by decide) (by decide) ?_
  intro m f g h
  rw [rename,rename,h 3 (by decide),h 5 (by decide)]
  exact .same

private theorem mergeZero : Merge 0 zeroLaw := by
  refine Merge.block (k:=5) ?_
  let guards : List (Rest.Guard 6) := [.lit 4 0,.lit 3 2,.pair 3 4 2]
  change Merge 5 (Rest.guard guards ((entryF 0 5 2 1 0).imp (.eq 0 4)))
  refine mergeGuards guards rfl ?_
  refine Merge.row (by decide : 0 ≤ 1) (by decide) (by decide) (by decide) ?_
  intro m f g h
  rw [rename,rename,h 0 (by decide),h 4 (by decide)]
  exact .same

private theorem mergeConst (v : Bool) : Merge 0 (constLaw v) := by
  refine Merge.block (k:=6) ?_
  let guards : List (Rest.Guard 7) :=
    [.lit 5 0,.lit 4 1,.lit 3 ⟨truthTag v,by cases v <;> decide⟩,.pair 3 5 2]
  change Merge 6 (Rest.guard guards ((entryF 1 6 2 1 0).imp (sign v 0 4)))
  refine mergeGuards guards rfl ?_
  refine Merge.row (by decide : 1 ≤ 1) (by decide) (by decide) (by decide) ?_
  intro m f g h
  cases v <;> simp only [sign,Bool.false_eq_true,ite_false,ite_true,rename,
    h 0 (by decide),h 4 (by decide)] <;> exact .same

theorem mergeBasic : Merge 0 basic :=
  (mergeHead.both mergeZero).both ((mergeConst true).both (mergeConst false))

theorem mergeTail : Merge 0 tailLaw := by
  refine Merge.block (k:=10) ?_
  let nums : List (Rest.Guard 11) := [.lit 9 0,.lit 8 1]
  let pairs : List (Rest.Guard 11) := [.pair 9 6 5,.pair 9 7 4,.pair 3 2 1]
  change Merge 10 (Rest.guard nums ((plus 7 8 6).imp
    (Rest.guard pairs ((entryF 0 10 5 1 0).imp (entryF 0 10 4 2 0)))))
  refine mergeGuards nums rfl ?_
  refine Merge.imp ?_ (mergeGuards pairs rfl ?_)
  · intro m f g h
    rw [Line.rename_plus,Line.rename_plus,h 7 (by decide),h 8 (by decide),h 6 (by decide)]
  refine Merge.row (by decide : 0 ≤ 1) (by decide) (by decide) (by decide) ?_
  intro m f g h
  rw [entryMap,entryMap,h 4 (by decide),h 2 (by decide),h 0 (by decide)]
  exact .entry (by decide)

theorem mergeNext : Merge 0 nextLaw := by
  refine Merge.block (k:=9) ?_
  let guards : List (Rest.Guard 10) :=
    [.lit 8 0,.lit 7 1,.lit 6 2,.pair 5 8 4,.pair 7 4 3,.pair 6 3 2]
  change Merge 9 (Rest.guard guards ((entryF 0 9 2 1 0).imp (nextResult 9 5 1 0 7)))
  refine mergeGuards guards rfl ?_
  refine Merge.row (by decide : 0 ≤ 1) (by decide) (by decide) (by decide) ?_
  intro m f g h
  rw [nextResultMap,nextResultMap,h 5 (by decide),h 1 (by decide),h 0 (by decide),h 7 (by decide)]
  exact .ex (.both (.entry (by decide : 0 ≤ 1)) .same)

private theorem negMap (g : Fin n → Fin m) :
    rename g (negResult t x a b w) = negResult (g t) (g x) (g a) (g b) (g w) := by
  simp only [negResult,Line.rename_ex,Line.rename_and,entryMap,Row.Propositional.law,rename]
  rfl

theorem mergeNeg : Merge 0 negLaw := by
  refine Merge.block (k:=6) ?_
  let guards : List (Rest.Guard 7) := [.lit 0 1,.lit 5 4,.pair 5 4 3]
  change Merge 6 (Rest.guard guards ((entryF 1 6 3 2 1).imp (negResult 6 4 2 1 0)))
  refine mergeGuards guards rfl ?_
  refine Merge.row (by decide : 1 ≤ 1) (by decide) (by decide) (by decide) ?_
  intro m f g h
  rw [negMap,negMap,h 4 (by decide),h 2 (by decide),h 1 (by decide),h 0 (by decide)]
  exact .ex (.both (.entry (by decide : 1 ≤ 1)) .same)

end Q5Bounds.Frontend.SetProof.Prepared.Comparison.Root.Proof.Scan
end
