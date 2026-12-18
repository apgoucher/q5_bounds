import Q5Bounds.Theory.VonNeumannArithmetic

namespace Q5Bounds.Frontend.Source.Forcing
open LaverWA0 VonNeumannArithmetic
open SetArithmetic (Holds)
variable {V : Type} {m : V → V → Prop}

/-- Arguments of the defining formula are U, decoder data, prior
history, the node code and an assignment. It can inspect truth at
earlier nodes under arbitrary assignments. -/
structure SyntaxStep (m : V → V → Prop) where
  step : V → V → (V → V → Prop) → V → V → Prop
  formula : ∀ {n}, Fin n → Fin n → Fin n → Fin n → Fin n → HF.Formula n
  spec : ∀ {n} (u d g a x : Fin n) (ρ : Fin n → V),
    Holds m (formula u d g a x) ρ ↔ step (ρ u) (ρ d) (Entry m (ρ g)) (ρ a) (ρ x)
  small : ∀ U D R a x, step U D R a x → m x U
  congr : ∀ U D (R T : V → V → Prop) a, (∀ b, m b a → ∀ x, R b x ↔ T b x) →
    ∀ x, step U D R a x ↔ step U D T a x

namespace SyntaxStep
variable (S : SyntaxStep m)

def historyF {n} (u d g a : Fin n) : HF.Formula n :=
  let t := entry g.succ.succ 1 0
  let v := S.formula u.succ.succ d.succ.succ g.succ.succ 1 0
  .all (.imp (.mem 0 a.succ) (.all (andF (.imp t v) (.imp v t))))

def satF {n} (u d a x : Fin n) : HF.Formula n :=
  ex (andF (S.historyF u.succ d.succ 0 a.succ)
    (S.formula u.succ d.succ 0 a.succ x.succ))

end SyntaxStep
end Q5Bounds.Frontend.Source.Forcing
