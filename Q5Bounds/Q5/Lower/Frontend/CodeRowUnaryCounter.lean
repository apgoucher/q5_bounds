import Q5Bounds.Q5.Lower.Frontend.CodeRowUnaryReport

/-! # Supplying a comparison candidate to all unary scanners

Choose the table bound before the scanner chooses its search limit.
The original assignment fixes the seven fields for the comparison test.
-/
noncomputable section
namespace Q5Bounds.Frontend.SetProof.Row.Rejection.Probe.One.Counter
open Q5Bounds.Q5.Lower
open LaverWA0 VonNeumannArithmetic
open MP.Witness.Reach (Base)
open Trail (Fits)
open AddSeed (Pf pad)
open DecoderArithmetic
open private Unpair.beforeStart Unpair.beforeStep
  from Q5Bounds.Q5.Lower.Frontend.CodeDecoderNextOrder
variable {n : Nat} {Γ : List (HF.Formula n)} {v L s : Fin n}

def Missing (Γ : List (HF.Formula n)) (f : Fin 17 → Fin n)
    (c d v x y a r s : Fin n) : Prop :=
  ∀ {m : Nat} {Δ : List (HF.Formula m)} {g : Fin n → Fin m},
    Force.extend g Γ Δ → Base Δ → ∀ L Z l D M,
    Bounded Δ L (g (f 12)) (g (f 11)) (g (f 6)) (g (f 5)) (g (f 4)) →
    Pf Δ (.mem (g s) L) 0 →
    Fits Δ (stage.view (slots L Z (g (f 12)) l D M (g (f 11)) (g (f 6)) (g (f 5))
      (g (f 4)) (g c) (g d) (g v) (g x) (g y) (g a) (g r))
      MatrixEval.RejectPath.Unary.missing) (2^238)

/-- The unused substitution register can still be filled with zero
when the scanner is requested above a table code instead of zero. -/
theorem zeroLess (A : Base Γ) (ns : Pf Γ (number s) 0) (zero : Pf Γ (empty v) 0)
    (nl : Pf Γ (number L) 0) (bound : Pf Γ (.mem s L) 0) :
    Pf Γ (.mem v L) 66000 := by
  have c : Values.Cases Γ (Unpair.before 1 0) v 320 := by
    refine ⟨by decide +kernel,?_,?_⟩
    · intro m Δ f k i e
      exact Unpair.beforeStart (A.facts.data.map k).basis.env
        (Values.carry k (pad zero (by decide))) e
    intro m Δ f k i j t h
    exact Unpair.beforeStep (a:=f v) t h
  have w := c.induct A.facts.data.seed (MP.Witness.Reach.Grow.comparisons A).empty
    (pad ns (by decide))
  exact pad (MP.Strict.weakStrict A.facts (pad ns (by decide)) (pad nl (by decide)) w bound)
    (by decide)

end Q5Bounds.Frontend.SetProof.Row.Rejection.Probe.One.Counter
end
