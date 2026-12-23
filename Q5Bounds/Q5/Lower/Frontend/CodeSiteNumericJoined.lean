import Q5Bounds.Q5.Lower.Frontend.CodeSiteNumericJoinBase
import Q5Bounds.Q5.Lower.Frontend.CodeSiteNumericBinderIssue
import Q5Bounds.Q5.Lower.Frontend.CodeSiteNumericScanArith

/-! # Joining the six arithmetic and bounded quantifier laws

All code-building guards mention only the operands and intermediate
results. After removing them the sole occurrence of the table in a
premise is the parent entry. Its consequences vary positively with
the table, including under the bounded universal in either sign. -/
noncomputable section
namespace Q5Bounds.Frontend.SetProof.Prepared.Comparison.Root.Proof.Scan
open Q5Bounds.Q5.Lower
open LaverWA0 VonNeumannArithmetic CodeInduction
open SetArithmetic (rename)
open private Line.rename_pair Line.rename_num Line.rename_ex Line.rename_and
  from Q5Bounds.Q5.Lower.Frontend.CodeLineTheory
variable {n k : Nat} {t p a b x y z o s : Fin n} {P : HF.Formula n}

private def independent (t : Fin n) : Rest.Guard n → Bool
  | .lit i _ => decide (i ≠ t)
  | .pair i j h => decide (i ≠ t ∧ j ≠ t ∧ h ≠ t)

private theorem mergeGuards (gs : List (Rest.Guard n)) (ok : gs.all (independent t))
    (src : Merge t P) : Merge t (Rest.guard gs P) := by
  induction gs with
  | nil => exact src
  | cons a gs ih =>
    rw [List.all_cons,Bool.and_eq_true] at ok
    change Merge t (a.test.imp (Rest.guard gs P))
    refine Merge.imp ?_ (ih ok.2)
    intro m f g h
    cases a with
    | lit i j =>
      have ht : i ≠ t := of_decide_eq_true ok.1
      rw [Rest.Guard.test,Line.rename_num,Line.rename_num,h i ht]
    | pair i j r =>
      have ht : i ≠ t ∧ j ≠ t ∧ r ≠ t := of_decide_eq_true ok.1
      rw [Rest.Guard.test,Line.rename_pair,Line.rename_pair,h i ht.1,h j ht.2.1,h r ht.2.2]

private theorem mergeTwo (kind : Rest.Kind) (hk : k ≤ 1)
    (away : p ≠ t ∧ a ≠ t ∧ b ≠ t ∧ x ≠ t ∧ y ≠ t ∧ s ≠ t ∧ o ≠ t) :
    Merge t ((entryF k t p a b).imp (kind.two t x y s b o)) := by
  obtain ⟨hp,ha,hb,hx,hy,hs,ho⟩ := away
  refine Merge.row hk hp ha hb ?_
  intro m f g h
  rw [Rest.Kind.twoMap,Rest.Kind.twoMap,h x hx,h y hy,h s hs,h b hb,h o ho]
  exact Change.two kind

private theorem mergeBinder (every : Bool)
    (away : p ≠ t ∧ a ≠ t ∧ b ≠ t ∧ x ≠ t ∧ y ≠ t ∧ z ≠ t ∧ o ≠ t) :
    Merge t ((entryF 1 t p a b).imp (Rest.bindResult every t x y a b z o)) := by
  obtain ⟨hp,ha,hb,hx,hy,hz,ho⟩ := away
  refine Merge.row (by decide : 1 ≤ 1) hp ha hb ?_
  intro m f g h
  rw [Rest.bindMap,Rest.bindMap,h x hx,h y hy,h a ha,h b hb,h z hz,h o ho]
  exact Change.bindResult every

private theorem mergeAdd : Merge 0 Rest.addLaw := by
  refine Merge.block (k:=10) ?_
  unfold Rest.addBody
  refine mergeGuards _ (by decide) ?_
  apply mergeTwo <;> decide

private theorem mergeMul : Merge 0 Rest.mulLaw := by
  refine Merge.block (k:=11) ?_
  unfold Rest.mulBody
  refine mergeGuards _ (by decide) ?_
  apply mergeTwo <;> decide

private theorem mergeEq : Merge 0 Rest.eqLaw := by
  refine Merge.block (k:=10) ?_
  unfold Rest.eqBody
  refine mergeGuards _ (by decide) ?_
  apply mergeTwo <;> decide

private theorem mergeLt : Merge 0 Rest.ltLaw := by
  refine Merge.block (k:=23) ?_
  unfold Rest.ltBody
  refine mergeGuards _ (by decide) ?_
  apply mergeTwo <;> decide

private theorem byIndex (u : Fin (1+k)) (h : u = shiftSlots 1 k 0)
    (P : HF.Formula (1+k)) (a : Merge u P) : Merge (0 : Fin 1) (universals 1 k P) := by
  subst u
  exact Merge.block a

private theorem mergeSomeBody : Merge (28 : Fin 29) Rest.someBody := by
  unfold Rest.someBody
  refine mergeGuards (t:=(28 : Fin 29)) _ (by decide) ?_
  exact mergeBinder false (by decide)

private theorem mergeSome : Merge 0 Rest.someLaw :=
  byIndex (k:=28) 28 rfl Rest.someBody mergeSomeBody

private theorem mergeAllBody : Merge (29 : Fin 30) Rest.allBody := by
  unfold Rest.allBody
  refine mergeGuards (t:=(29 : Fin 30)) _ (by decide) ?_
  exact mergeBinder true (by decide)

private theorem mergeAll : Merge 0 Rest.allLaw :=
  byIndex (k:=29) 29 rfl Rest.allBody mergeAllBody

theorem mergeRest (p : HF.Formula 1) (h : p ∈ Rest.laws) : Merge 0 p := by
  simp only [Rest.laws,List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl|rfl|rfl|rfl|rfl|rfl
  · exact mergeAdd
  · exact mergeMul
  · exact mergeEq
  · exact mergeLt
  · exact mergeSome
  exact mergeAll

private theorem resultMap {m} (gate : GateKind) (f : Fin n → Fin m) (t x y a b o : Fin n) :
    rename f (gate.result t x y a b o) =
      gate.result (f t) (f x) (f y) (f a) (f b) (f o) := by
  simp only [GateKind.result,GateKind.second,Line.rename_ex,Line.rename_and,entryMap,
    GateKind.bit,Row.Propositional.law,GateKind.relMap,rename]
  rfl

theorem mergeGate (s : GateKind) : Merge 0 s.rowLaw := by
  refine Merge.block (k:=8) ?_
  let guards : List (Rest.Guard 9) :=
    [.lit 0 1, .lit 7 ⟨s.tag, by cases s <;> decide⟩, .pair 6 5 4, .pair 7 4 3]
  change Merge 8 (Rest.guard guards ((entryF 1 8 3 2 1).imp (s.result 8 6 5 2 1 0)))
  refine mergeGuards guards rfl ?_
  refine Merge.row (by decide : 1 ≤ 1) (by decide) (by decide) (by decide) ?_
  intro m f g h
  rw [resultMap,resultMap,h 6 (by decide),h 5 (by decide),h 2 (by decide),
    h 1 (by decide),h 0 (by decide)]
  exact .ex (.both (.entry (by decide : 1 ≤ 1))
    (.ex (.both (.entry (by decide : 1 ≤ 1)) .same)))

end Q5Bounds.Frontend.SetProof.Prepared.Comparison.Root.Proof.Scan
end
