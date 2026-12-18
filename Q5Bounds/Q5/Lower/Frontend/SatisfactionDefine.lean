import Q5Bounds.Q5.Lower.Frontend.SatisfactionDecode

noncomputable section
namespace Q5Bounds.Frontend.Source.Forcing.Arithmetic.Test.Definable
open LaverWA0 VonNeumannArithmetic

inductive Term (n : Nat) where
  | var (i : Fin n)
  | lit (k : Nat)
  | succ (x : Term n)
  | mul (x y : Term n)
  | pair (x y : Term n)

inductive Formula : Nat → Type where
  | eq {n} (x y : Term n) : Formula n
  | lt {n} (x y : Term n) : Formula n
  | and {n} (p q : Formula n) : Formula n
  | or {n} (p q : Formula n) : Formula n
  | imp {n} (p q : Formula n) : Formula n
  | some {n} (p : Formula (n+1)) : Formula n
  | all {n} (p : Formula (n+1)) : Formula n

variable {n l : Nat}

def up (σ : Fin n → Fin l) (i : Fin n) := (σ i).succ

def lift (σ : Fin n → Fin l) : Fin (n+1) → Fin (l+1) := Fin.cases 0 (up σ)

def Term.compile : Term n → {l : Nat} → (Fin n → Fin l) → Fin l → HF.Formula l
  | .var i, _, σ, z => .eq z (σ i)
  | .lit k, _, _, z => numeralF z k
  | .succ x, _, σ, z => ex (andF (x.compile (up σ) 0) (successor 0 z.succ))
  | .mul x y, _, σ, z => ex (ex (andF (x.compile (up (up σ)) 1)
      (andF (y.compile (up (up σ)) 0) (prodF 1 0 z.succ.succ))))
  | .pair x y, _, σ, z => ex (ex (andF (x.compile (up (up σ)) 1)
      (andF (y.compile (up (up σ)) 0) (pairF 1 0 z.succ.succ))))

def Formula.compile : {n : Nat} → Formula n → {l : Nat} → (Fin n → Fin l) → HF.Formula l
  | _, .eq x y, _, σ => ex (andF (x.compile (up σ) 0) (y.compile (up σ) 0))
  | _, .lt x y, _, σ => ex (ex (andF (x.compile (up (up σ)) 1)
      (andF (y.compile (up (up σ)) 0) (.mem 1 0))))
  | _, .and p q, _, σ => andF (p.compile σ) (q.compile σ)
  | _, .or p q, _, σ => orF (p.compile σ) (q.compile σ)
  | _, .imp p q, _, σ => .imp (p.compile σ) (q.compile σ)
  | _, .some p, _, σ => ex (andF (number 0) (p.compile (lift σ)))
  | _, .all p, _, σ => .all (.imp (number 0) (p.compile (lift σ)))

end Q5Bounds.Frontend.Source.Forcing.Arithmetic.Test.Definable
end
