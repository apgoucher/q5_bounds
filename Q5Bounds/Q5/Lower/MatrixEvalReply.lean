import Q5Bounds.Q5.Lower.MatrixEvalComplete

/-! Combining a syntactic rejection test with bounded matrix evaluation.
Only the first component of a valid proof code is needed after the
rejection branch has been excluded. -/

namespace Q5Bounds.Q5.Lower.MatrixEval

open LaverWA0

/-- Slot 3 keeps the input while slot 1 is reused for its first component.
The evaluator binds its private slots starting at 2. -/
def check : P :=
  .ex 3 (.both (.eq (.var 3) (.var 1)) <|
    .ex 2 (.ex 1 (.both (.eq (Coding.pair (E.var 1) (.var 2)) (.var 3)) Table.accept)))

theorem check_sound {ρ : Nat → Nat} {p : Matrix} (hp : RawEndpoint.Bounded p)
    (d : Nat) (code : ρ 1 = CodePair.join (MatrixCode.encode p) d)
    (yes : check.eval ρ) : witnessed p (ρ 0) := by
  change ∃ w, w = ρ 1 ∧ ∃ y x, CodePair.join x y = w ∧
    Table.accept.eval (extend (extend (extend ρ 3 w) 2 y) 1 x) at yes
  obtain ⟨w,rfl,y,x,e,h⟩ := yes
  obtain ⟨rfl,rfl⟩ := CodePair.join_eq.mp (e.trans code)
  obtain ⟨T,A,ok,hit⟩ := Table.accepted h
  exact accepts ok hp _ hit

theorem check_complete {ρ : Nat → Nat} {p : Matrix} (hp : RawEndpoint.Bounded p)
    (d : Nat) (code : ρ 1 = CodePair.join (MatrixCode.encode p) d)
    (h : witnessed p (ρ 0)) : check.eval ρ := by
  change ∃ w, w = ρ 1 ∧ ∃ y x, CodePair.join x y = w ∧
    Table.accept.eval (extend (extend (extend ρ 3 w) 2 y) 1 x)
  exact ⟨ρ 1,rfl,d,MatrixCode.encode p,code.symm,table_of_true hp rfl h⟩

end Q5Bounds.Q5.Lower.MatrixEval
