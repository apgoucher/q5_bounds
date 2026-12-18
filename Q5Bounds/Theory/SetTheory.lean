import Mathlib.Tactic.Tauto
import Mathlib.Logic.Equiv.Basic

/-! The membership language, its semantics and the six fixed axioms of ZF. -/

namespace LaverWA0.HF

/-- The pure membership language with equality and de Bruijn variables.
Negation, conjunction and existential quantification have their usual
classical definitions from falsity, implication and universal quantification. -/
inductive Formula : Nat → Type where
  | bot {n} : Formula n
  | eq {n} (i j : Fin n) : Formula n
  | mem {n} (i j : Fin n) : Formula n
  | imp {n} (p q : Formula n) : Formula n
  | all {n} (p : Formula (n+1)) : Formula n

end LaverWA0.HF

namespace LaverWA0.CutoffReflection

universe u
variable {A : Type u}

/-- Satisfaction over raw representatives; equality is interpreted by eqv,
and a quantified representative must lie in the specified domain. -/
def Eval (eqv mem : A → A → Prop) (domain : A → Prop) :
    {n : Nat} → HF.Formula n → (Fin n → A) → Prop
  | _, .bot, _ => False
  | _, .eq i j, ρ => eqv (ρ i) (ρ j)
  | _, .mem i j, ρ => mem (ρ i) (ρ j)
  | _, .imp p q, ρ => Eval eqv mem domain p ρ → Eval eqv mem domain q ρ
  | _, .all p, ρ => ∀ x, domain x → Eval eqv mem domain p (Fin.cases x ρ)

end LaverWA0.CutoffReflection

namespace LaverWA0.PureZFCore
open HF (Formula)

private abbrev neg {n} (a : Formula n) := a.imp .bot
private def conj {n} (a b : Formula n) := neg (a.imp (neg b))
private def disj {n} (a b : Formula n) := (neg a).imp b
private def bothWays {n} (a b : Formula n) := conj (a.imp b) (b.imp a)
private def ex {n} (a : Formula (n+1)) : Formula n := neg (.all (neg a))

private def subset {n} (x y : Fin n) : Formula n := .all (.imp (.mem 0 x.succ) (.mem 0 y.succ))
private def empty {n} (x : Fin n) : Formula n := .all (neg (.mem 0 x.succ))
private def successor {n} (x y : Fin n) : Formula n :=
  .all (bothWays (.mem 0 y.succ) (disj (.mem 0 x.succ) (.eq 0 x.succ)))

inductive Axiom where
  | extensionality | pairing | union | powerSet | infinity | foundation
  deriving DecidableEq

def sentence : Axiom → Formula 0
  | .extensionality => .all (.all (.imp (.all (bothWays (.mem 0 2) (.mem 0 1))) (.eq 1 0)))
  | .pairing => .all (.all (ex (.all (bothWays (.mem 0 1) (disj (.eq 0 3) (.eq 0 2))))))
  | .union => .all (ex (.all (bothWays (.mem 0 1) (ex (conj (.mem 0 3) (.mem 1 0))))))
  | .powerSet => .all (ex (.all (bothWays (.mem 0 1) (subset 0 2))))
  | .infinity => ex (conj (ex (conj (.mem 0 1) (empty 0)))
      (.all (.imp (.mem 0 1) (ex (conj (.mem 0 2) (successor 1 0))))))
  | .foundation => .all (.imp (ex (.mem 0 1))
      (ex (conj (.mem 0 1) (.all (.imp (.mem 0 2) (neg (.mem 0 1)))))))

end LaverWA0.PureZFCore
