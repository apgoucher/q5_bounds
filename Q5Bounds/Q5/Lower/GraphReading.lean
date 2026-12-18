import Q5Bounds.Q5.Lower.GraphTable

/-! # Reading bounded forcing in a transitive set

The two set parameters E and M encode the atomic forcing relations.
All quantifiers in the remaining computation can run in any transitive
set containing the tables, the order and the list of names.
-/
namespace Q5Bounds.Q5.Lower.GraphKit.Table
open LaverWA0 VonNeumannArithmetic

variable {n : Nat}

def compile {k} : HF.Formula k → {n : Nat} →
    Fin n → Fin n → Fin n → Fin n → Fin n → Fin n → (Fin k → Fin n) → HF.Formula n
  | .bot, _, _, _, _, _, _, _, _ => .bot
  | .eq i j, _, p, _, _, _, e, _, σ => hasF e p (σ i) (σ j)
  | .mem i j, _, p, _, _, _, _, b, σ => hasF b p (σ i) (σ j)
  | .imp φ ψ, _, p, c, d, s, e, b, σ =>
    .all (.imp (.mem 0 c.succ) (.imp (entry d.succ 0 p.succ)
      (.imp (compile φ 0 c.succ d.succ s.succ e.succ b.succ (Fin.succ ∘ σ))
        (compile ψ 0 c.succ d.succ s.succ e.succ b.succ (Fin.succ ∘ σ)))))
  | .all φ, _, p, c, d, s, e, b, σ =>
    .all (.imp (.mem 0 s.succ)
      (compile φ p.succ c.succ d.succ s.succ e.succ b.succ (Fin.cases 0 (Fin.succ ∘ σ))))

def run (φ : HF.Formula n) : HF.Formula (n+6) :=
  compile φ 0 1 2 3 4 5 (fun i => i.succ.succ.succ.succ.succ.succ)

end Q5Bounds.Q5.Lower.GraphKit.Table
