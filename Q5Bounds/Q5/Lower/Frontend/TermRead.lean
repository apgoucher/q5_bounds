import Q5Bounds.Q5.Lower.Frontend.SatisfactionParser

noncomputable section
namespace Q5Bounds.Frontend.Source.Forcing.Arithmetic.Test.Terms
open LaverWA0 VonNeumannArithmetic
open SetArithmetic (Holds two three rename holds_rename three_map)
variable {V : Type} {m : V → V → Prop}
variable (B : HF.Formula 3)

private def nextF {n} (a b : Fin n) : HF.Formula n :=
  andF (.mem b a) (andF (number b)
    (ex (ex (andF (empty 1) (andF (pairF b.succ.succ 1 0) (tagged 2 a.succ.succ 0))))))

private def child (m : V → V → Prop) (a b : V) :=
  Holds m (nextF 0 1) (two a b)

private theorem child_lt {a b : V} (p : child m a b) : m b a :=
  ((eval_and ..).mp p).1

private def sole (m : V → V → Prop) (U σ a x : V) : Prop :=
  m x U ∧ Holds m B (three σ a x) ∧ ∀ y, m y U → Holds m B (three σ a y) → y = x

private def onlyF {n} (u σ a x : Fin n) : HF.Formula n :=
  andF (.mem x u) (andF (rename (three σ a x) B) (.all (.imp (.mem 0 u.succ)
    (.imp (rename (three σ.succ a.succ 0) B) (.eq 0 x.succ)))))

private theorem only_spec {n} (u σ a x : Fin n) (ρ : Fin n → V) :
    Holds m (onlyF B u σ a x) ρ ↔ sole B m (ρ u) (ρ σ) (ρ a) (ρ x) := by
  simp only [onlyF,eval_and,eval_mem,holds_rename,three_map,eval_all,eval_imp,eval_eq,
    Fin.cases_succ,Fin.cases_zero]
  rfl

private def base (m : V → V → Prop) (U σ a x : V) : Prop :=
  sole B m U σ a x ∨ Empty m x ∧ ¬∃ y, sole B m U σ a y

private def step (m : V → V → Prop) (U σ : V) (R : V → V → Prop) (a x : V) : Prop :=
  m x U ∧ ((∃ b, child m a b ∧ R b x) ∨ (¬∃ b, child m a b) ∧ base B m U σ a x)

private def stepF {n} (u σ g a x : Fin n) : HF.Formula n :=
  andF (.mem x u) (orF (ex (andF (rename (two a.succ 0) (nextF 0 1)) (entry g.succ 0 x.succ)))
    (andF (.imp (ex (rename (two a.succ 0) (nextF 0 1))) .bot) (orF (onlyF B u σ a x)
      (andF (empty x) (.imp (ex (onlyF B u.succ σ.succ a.succ 0)) .bot)))))

def recursion (m : V → V → Prop) : SyntaxStep m where
  step := step B m
  formula := stepF B
  spec := by
    intro n u σ g a x ρ
    simp only [stepF,eval_and,eval_mem,eval_or,eval_ex,eval_imp,eval_empty,eval_entry,
      holds_rename,SetArithmetic.two_map,only_spec,Fin.cases_succ,Fin.cases_zero]
    rfl
  small := fun _ _ _ _ _ p => p.1
  congr := by
    intro U σ R T a h x
    apply and_congr Iff.rfl
    apply or_congr _ Iff.rfl
    exact exists_congr fun b => and_congr_right fun e => h b (child_lt e) x

end Q5Bounds.Frontend.Source.Forcing.Arithmetic.Test.Terms
end
