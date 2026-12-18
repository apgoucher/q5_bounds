import Q5Bounds.Theory.SetTheory

/-! Relativisation of pure formulas to a set. -/

namespace Q5Bounds.Choice.Relativize

open LaverWA0.HF (Formula)

def rel {r} : Formula r → {m : ℕ} → Fin m → (Fin r → Fin m) → Formula m
  | .bot, _, _, _ => .bot
  | .eq i j, _, _, vs => .eq (vs i) (vs j)
  | .mem i j, _, _, vs => .mem (vs i) (vs j)
  | .imp p q, _, c, vs => .imp (rel p c vs) (rel q c vs)
  | .all p, _, c, vs => .all (.imp (.mem 0 c.succ)
      (rel p c.succ (Fin.cases 0 (Fin.succ ∘ vs))))

end Q5Bounds.Choice.Relativize
