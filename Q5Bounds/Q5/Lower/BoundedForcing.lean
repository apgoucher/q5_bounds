import Q5Bounds.Choice.InternalForcing

/-! # Translating forcing with a fixed set of representatives -/

namespace Q5Bounds.Q5.Lower.Superhuge.GroundTransfer

open LaverWA0 VonNeumannArithmetic
open SetArithmetic (rename)
open Q5Bounds.Choice.SetForcing
open Atomic (five)

namespace Restricted

/-- The variable slots before the tuple are the condition, carrier,
order relation and set of names, in that order. -/
def translate (a : Atomic) {k : Nat} : HF.Formula k → {n : Nat} →
    Fin n → Fin n → Fin n → Fin n → (Fin k → Fin n) → HF.Formula n
  | .bot, _, _, _, _, _, _ => .bot
  | .eq i j, _, p, c, d, _, σ => rename (five p (σ i) (σ j) c d) a.equal
  | .mem i j, _, p, c, d, _, σ => rename (five p (σ i) (σ j) c d) a.member
  | .imp φ ψ, _, p, c, d, b, σ =>
    .all (.imp (.mem 0 c.succ) (.imp (entry d.succ 0 p.succ)
      (.imp (translate a φ 0 c.succ d.succ b.succ (Fin.succ ∘ σ))
        (translate a ψ 0 c.succ d.succ b.succ (Fin.succ ∘ σ)))))
  | .all φ, _, p, c, d, b, σ =>
    .all (.imp (.mem 0 b.succ)
      (translate a φ p.succ c.succ d.succ b.succ (Fin.cases 0 (Fin.succ ∘ σ))))

def slots {k : Nat} (i : Fin k) : Fin (k+4) := i.succ.succ.succ.succ

def test (a : Atomic) {k : Nat} (φ : HF.Formula k) : HF.Formula (k+4) :=
  translate a φ 0 1 2 3 slots

end Restricted

end Q5Bounds.Q5.Lower.Superhuge.GroundTransfer
