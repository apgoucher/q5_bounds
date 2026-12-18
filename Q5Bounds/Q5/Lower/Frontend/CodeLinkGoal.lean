import Q5Bounds.Q5.Lower.Frontend.CodeLinkUnary

/-! # The price of the setup conversion for the shared decoder -/
noncomputable section
namespace Q5Bounds.Frontend.CodeInduction.ForcedFinish.Link
open Q5Bounds.Q5.Lower
open LaverWA0 YesMetaZFC.Logic YesMetaZFC.Logic.FirstOrder
open CutoffCompactness ScopeCalculus MoveLive
open RawAccessibleNames (guard)
open Source (Deduction)
open private memAt edgeAt inside lawAt from Q5Bounds.Q5.Lower.Frontend.CodeLinkRequest

private theorem thin {p q : Form Env} (a b i j s t c : Form Env)
    (hp : p = bare a b i j s t c)
    (hq : q = full a b i j s t c (guard (field 0)) (guard (field 8))
      (guard (field 9)) (guard (field 10))) (bound : formulaRank q ≤ 2^255) :
    formulaRank p ≤ 2^255 := by
  subst p q
  exact bareRank bound

theorem testsAt_rank : formulaRank testsAt ≤ 2^255 :=
  thin (memAt (η 0) (η 1)) edgeAt (inside 8) (inside 9) (inside 10)
    lawAt (check Line.acceptable) rfl rfl (packetRank255 cap255)

private theorem bound (a b : Form base) (u : Form Env)
    (e : b = guardedEx base 11 u) (c : Convert a b 21) (h : formulaRank u ≤ 2^255) :
    formulaRank a + 16 ≤ 2^256 := by
  have w : formulaRank b ≤ 2^255 + 88 := by
    rw [e]
    exact (ranks (F:=base) 11 u).1.trans (Nat.add_le_add_right (max_le (by decide) h) _)
  exact (Nat.add_le_add_right (c.upper.trans (Nat.add_le_add_right w _)) _).trans (by decide)

theorem goal_rank : formulaRank goal + 16 ≤ 2^256 :=
  bound goal witnesses testsAt rfl decode testsAt_rank

/-- The conversion from the pure formula uses 21 logical nodes, ten
conjunctions and eleven existential binders. The final cut costs one. -/
theorem fromGoal (producer : Deduction start goal (2^256) (2^256-253)) :
    Deduction start (request Line.acceptable (laws (attached links))) (2^256) (2^256) :=
  toRequest ((decode.run goal_rank producer).enlarge le_rfl (by decide))

end Q5Bounds.Frontend.CodeInduction.ForcedFinish.Link
end
