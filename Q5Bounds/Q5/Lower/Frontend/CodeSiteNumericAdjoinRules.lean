import Q5Bounds.Q5.Lower.Frontend.CodeSiteNumericAdjoinBlock

/-! # The parent in each of the seventeen concrete rows -/
noncomputable section
namespace Q5Bounds.Frontend.SetProof.Prepared.Comparison.Root.Proof.Scan
open Q5Bounds.Q5.Lower
open LaverWA0 VonNeumannArithmetic CodeInduction
open SetArithmetic (rename)
open Source.Forcing.Arithmetic.Test (pairF numeralF)
open private Line.rename_and Line.rename_plus Line.rename_ex
  from Q5Bounds.Q5.Lower.Frontend.CodeLineTheory
open private independent from Q5Bounds.Q5.Lower.Frontend.CodeSiteNumericJoined
open private negMap from Q5Bounds.Q5.Lower.Frontend.CodeSiteNumericJoinCore
open private resultMap from Q5Bounds.Q5.Lower.Frontend.CodeSiteNumericJoined
variable {n m k : Nat} {t p a b x y z o s w : Fin n}

attribute [local irreducible] Overlay Attach entryF

private theorem overlayHead : Attach 0 headLaw := by
  refine Attach.policy (.head) ?_
  let guards : List (Rest.Guard 7) := [.lit 2 0,.pair 2 2 1,.pair 5 4 0]
  change Overlay 6 3 (Rest.guard guards ((entryF 0 6 1 0 3).imp (.eq 3 5)))
  refine Overlay.guards (j:=0) guards rfl ?_
  refine Overlay.row (by decide : 0 ≤ 1) (by decide) (by decide) (by decide) ?_
  intro m f g h
  rw [rename,rename,h 3 (by decide),h 5 (by decide)]
  exact .same

private theorem overlayZero : Attach 0 zeroLaw := by
  refine Attach.policy (.zero) ?_
  let guards : List (Rest.Guard 6) := [.lit 4 0,.lit 3 2,.pair 3 4 2]
  change Overlay 5 3 (Rest.guard guards ((entryF 0 5 2 1 0).imp (.eq 0 4)))
  refine Overlay.guards (j:=0) guards rfl ?_
  refine Overlay.row (by decide : 0 ≤ 1) (by decide) (by decide) (by decide) ?_
  intro m f g h
  rw [rename,rename,h 0 (by decide),h 4 (by decide)]
  exact .same

private theorem overlayConst (v : Bool) : Attach 0 (constLaw v) := by
  refine Attach.policy (.constant v) ?_
  let guards : List (Rest.Guard 7) :=
    [.lit 5 0,.lit 4 1,.lit 3 ⟨truthTag v,by cases v <;> decide⟩,.pair 3 5 2]
  change Overlay 6 4 (Rest.guard guards ((entryF 1 6 2 1 0).imp (sign v 0 4)))
  refine Overlay.guards (j:=0) guards rfl ?_
  refine Overlay.row (by decide : 1 ≤ 1) (by decide) (by decide) (by decide) ?_
  intro m f g h
  cases v <;> simp only [sign,Bool.false_eq_true,ite_false,ite_true,rename,
    h 0 (by decide),h 4 (by decide)] <;> exact .same

private theorem overlayTail : Attach 0 tailLaw := by
  refine Attach.policy (.tail) ?_
  let nums : List (Rest.Guard 11) := [.lit 9 0,.lit 8 1]
  let pairs : List (Rest.Guard 11) := [.pair 9 6 5,.pair 9 7 4,.pair 3 2 1]
  change Overlay 10 6 (Rest.guard nums ((plus 7 8 6).imp
    (Rest.guard pairs ((entryF 0 10 5 1 0).imp (entryF 0 10 4 2 0)))))
  refine Overlay.guards (j:=4) nums rfl ?_
  refine Overlay.imp ?_ (Overlay.guards (j:=0) pairs rfl ?_)
  · intro m f g h
    rw [Line.rename_plus,Line.rename_plus,h 7 (by decide),h 8 (by decide),h 6 (by decide)]
  refine Overlay.row (by decide : 0 ≤ 1) (by decide) (by decide) (by decide) ?_
  intro m f g h
  rw [entryMap,entryMap,h 4 (by decide),h 2 (by decide),h 0 (by decide)]
  exact .entry (by decide)

private theorem overlayNext : Attach 0 nextLaw := by
  refine Attach.policy (.next) ?_
  let guards : List (Rest.Guard 10) :=
    [.lit 8 0,.lit 7 1,.lit 6 2,.pair 5 8 4,.pair 7 4 3,.pair 6 3 2]
  change Overlay 9 6 (Rest.guard guards ((entryF 0 9 2 1 0).imp (nextResult 9 5 1 0 7)))
  refine Overlay.guards (j:=0) guards rfl ?_
  refine Overlay.row (by decide : 0 ≤ 1) (by decide) (by decide) (by decide) ?_
  intro m f g h
  rw [nextResultMap,nextResultMap,h 5 (by decide),h 1 (by decide),h 0 (by decide),h 7 (by decide)]
  exact .ex (.both (.entry (by decide : 0 ≤ 1)) .same)

private theorem overlayNeg : Attach 0 negLaw := by
  refine Attach.policy (.neg) ?_
  let guards : List (Rest.Guard 7) := [.lit 0 1,.lit 5 4,.pair 5 4 3]
  change Overlay 6 3 (Rest.guard guards ((entryF 1 6 3 2 1).imp (negResult 6 4 2 1 0)))
  refine Overlay.guards (j:=0) guards rfl ?_
  refine Overlay.row (by decide : 1 ≤ 1) (by decide) (by decide) (by decide) ?_
  intro m f g h
  rw [negMap,negMap,h 4 (by decide),h 2 (by decide),h 1 (by decide),h 0 (by decide)]
  exact .ex (.both (.entry (by decide : 1 ≤ 1)) .same)

private theorem overlayGate (s : GateKind) : Attach 0 s.rowLaw := by
  refine Attach.policy (.gate s) ?_
  let guards : List (Rest.Guard 9) :=
    [.lit 0 1, .lit 7 ⟨s.tag, by cases s <;> decide⟩, .pair 6 5 4, .pair 7 4 3]
  change Overlay 8 4 (Rest.guard guards ((entryF 1 8 3 2 1).imp (s.result 8 6 5 2 1 0)))
  refine Overlay.guards (j:=0) guards rfl ?_
  refine Overlay.row (by decide : 1 ≤ 1) (by decide) (by decide) (by decide) ?_
  intro m f g h
  rw [resultMap,resultMap,h 6 (by decide),h 5 (by decide),h 2 (by decide),
    h 1 (by decide),h 0 (by decide)]
  exact .ex (.both (.entry (by decide : 1 ≤ 1))
    (.ex (.both (.entry (by decide : 1 ≤ 1)) .same)))

private theorem overlayTwo (kind : Rest.Kind) (hk : k ≤ 1)
    (away : p ≠ t ∧ a ≠ t ∧ b ≠ t ∧ x ≠ t ∧ y ≠ t ∧ s ≠ t ∧ o ≠ t) :
    Overlay t 0 ((entryF k t p a b).imp (kind.two t x y s b o)) := by
  obtain ⟨hp,ha,hb,hx,hy,hs,ho⟩ := away
  refine Overlay.row hk hp ha hb ?_
  intro m f g h
  rw [Rest.Kind.twoMap,Rest.Kind.twoMap,h x hx,h y hy,h s hs,h b hb,h o ho]
  exact Change.two kind

private theorem overlayBinder (every : Bool)
    (away : p ≠ t ∧ a ≠ t ∧ b ≠ t ∧ x ≠ t ∧ y ≠ t ∧ z ≠ t ∧ o ≠ t) :
    Overlay t 0 ((entryF 1 t p a b).imp (Rest.bindResult every t x y a b z o)) := by
  obtain ⟨hp,ha,hb,hx,hy,hz,ho⟩ := away
  refine Overlay.row (by decide : 1 ≤ 1) hp ha hb ?_
  intro m f g h
  rw [Rest.bindMap,Rest.bindMap,h x hx,h y hy,h a ha,h b hb,h z hz,h o ho]
  exact Change.bindResult every

private theorem onGuards {Q : HF.Formula n} (gs : List (Rest.Guard n))
    (ok : gs.all (independent t)) (count : 0 + gs.length = k)
    (h : Overlay t 0 Q) : Overlay t k (Rest.guard gs Q) := by
  rw [← count]
  exact Overlay.guards gs ok h

private theorem overlayAdd : Attach 0 Rest.addLaw := by
  refine Attach.policy .add ?_
  change Overlay 10 6 Rest.addBody
  unfold Rest.addBody
  refine onGuards _ (by decide) rfl ?_
  apply overlayTwo <;> decide

private theorem overlayMul : Attach 0 Rest.mulLaw := by
  refine Attach.policy .mul ?_
  change Overlay 11 7 Rest.mulBody
  unfold Rest.mulBody
  refine onGuards _ (by decide) rfl ?_
  apply overlayTwo <;> decide

private theorem overlayEq : Attach 0 Rest.eqLaw := by
  refine Attach.policy .eq ?_
  change Overlay 10 6 Rest.eqBody
  unfold Rest.eqBody
  refine onGuards _ (by decide) rfl ?_
  apply overlayTwo <;> decide

private theorem overlayLt : Attach 0 Rest.ltLaw := by
  refine Attach.policy .lt ?_
  change Overlay 23 19 Rest.ltBody
  unfold Rest.ltBody
  refine onGuards _ (by decide) rfl ?_
  apply overlayTwo <;> decide

private theorem overlaySome : Attach 0 Rest.someLaw := by
  refine Attach.policy .some ?_
  change Overlay 28 24 Rest.someBody
  unfold Rest.someBody
  refine onGuards _ (by decide) rfl ?_
  apply overlayBinder
  decide

private theorem overlayAll : Attach 0 Rest.allLaw := by
  refine Attach.policy .all ?_
  change Overlay 29 25 Rest.allBody
  unfold Rest.allBody
  refine onGuards _ (by decide) rfl ?_
  apply overlayBinder
  decide

private theorem trivialRow : Attach 0 (.imp .bot .bot : HF.Formula 1) := by
  unfold Attach
  intro m d Γ f g h l r u v sm a
  exact Strong.pad a (by omega)

theorem attachSeventeen : Attach 0 (combined Rest.rest) := by
  have basic' : Attach 0 basic :=
    (overlayHead.both overlayZero).both ((overlayConst true).both (overlayConst false))
  have rest' : Attach 0 Rest.rest := overlayAdd.both (overlayMul.both (overlayEq.both
    (overlayLt.both (overlaySome.both (overlayAll.both trivialRow)))))
  exact basic'.both (overlayTail.both (overlayNext.both (overlayNeg.both ((overlayGate .both).both
    ((overlayGate .either).both ((overlayGate .arrow).both ((overlayGate .iff).both rest')))))))

end Q5Bounds.Frontend.SetProof.Prepared.Comparison.Root.Proof.Scan
end
