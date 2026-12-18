import Q5Bounds.Theory.VonNeumannArithmetic

/-! The syntax of forcing for pure formulas. -/

namespace Q5Bounds.Choice.SetForcing

open LaverWA0 VonNeumannArithmetic
open SetArithmetic (three rename)

/-- Pure formulas in the slots [condition, left name, right name,
carrier, order relation]. -/
structure Atomic where
  equal : HF.Formula 5
  member : HF.Formula 5

namespace Atomic
variable (A : Atomic)

def five {X : Type} (a b c d e : X) : Fin 5 → X :=
  Fin.cases a (Fin.cases b (three c d e))

theorem mapFive {X Y : Type} (f : X → Y) (a b c d e : X) :
    f ∘ five a b c d e = five (f a) (f b) (f c) (f d) (f e) :=
  funext (Fin.cases rfl fun i => Fin.cases rfl (fun k =>
    Fin.cases rfl (fun l => Fin.cases rfl (fun _ => rfl) l) k) i)

/-- Translate forcing into the pure language of the ground model. -/
def translate {r} : HF.Formula r → {n : ℕ} → Fin n → Fin n → Fin n →
    (Fin r → Fin n) → HF.Formula n
  | .bot, _, _, _, _, _ => .bot
  | .eq i k, _, p, c, d, σ => rename (five p (σ i) (σ k) c d) A.equal
  | .mem i k, _, p, c, d, σ => rename (five p (σ i) (σ k) c d) A.member
  | .imp φ ψ, _, p, c, d, σ => .all (.imp (.mem 0 c.succ) (.imp (entry d.succ 0 p.succ)
      (.imp (translate φ 0 c.succ d.succ (Fin.succ ∘ σ))
        (translate ψ 0 c.succ d.succ (Fin.succ ∘ σ)))))
  | .all φ, _, p, c, d, σ => .all (translate φ p.succ c.succ d.succ (Fin.cases 0 (Fin.succ ∘ σ)))

def slots {r} (i : Fin r) := i.succ.succ.succ

end Atomic
end Q5Bounds.Choice.SetForcing
