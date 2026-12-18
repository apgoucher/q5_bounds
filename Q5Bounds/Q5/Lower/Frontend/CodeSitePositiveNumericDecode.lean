import Q5Bounds.Q5.Lower.Frontend.CodeSitePositiveNumericHead
import Q5Bounds.Q5.Lower.Frontend.CodeSitePositiveNumericResult

/-! # Using the formula induction at the final numerical stack

The syntax scan and the result need not use the same representative
of one. The former determines the assignment length and the latter
determines the required truth bit.
-/

noncomputable section
namespace Q5Bounds.Frontend.SetProof.Prepared.Comparison.Root
open Q5Bounds.Q5.Lower
open Q5Bounds.Choice.SetForcing.Certificate (tripleF)
open LaverWA0 VonNeumannArithmetic
open CodeInduction
open SetArithmetic (rename)
open GraphKit (depth depth_rename depth_and depth_ex)
open Source.Forcing.Arithmetic.Test (pairF numeralF tagged)
open Strong (Pf K fit pad carry ap get extra)
open Row.MP.Witness.Reach (Base)
open Row.Rejection.Trail (Fits done)
open Row.Rejection.Probe.Logic.Special.Alignment (index indexMap indexSize Address)
open Row.Rejection.Term (tripleMap)
open private Line.rename_number Line.rename_comp Line.rename_and Line.rename_pair
  Line.rename_ex Line.rename_plus Line.rename_num
  from Q5Bounds.Q5.Lower.Frontend.CodeLineTheory
variable {n m d e k : Nat} {Γ : List (HF.Formula n)} {Δ : List (HF.Formula m)}
  {g : Fin n → Fin m} {good : HF.Formula 1}
  {T σ N r a b i j u x y z p h w o : Fin n}

open Row.MP (sat satMap)
open Search.Reflection.Operation.Forward.Joint (adjoinF)
variable {G : HF.Formula 1} {π : Fin 6 → Fin n} {ν H S : Fin n}

/-- The one-row answer for a bound variable at the head of the stack. -/
def HeadAnswer (Γ : List (HF.Formula n)) (good : HF.Formula 1) : Prop :=
  ∀ {m} {Δ : List (HF.Formula m)} {g : Fin n → Fin m},
    Force.extend g Γ Δ → ∀ z w y,
      AddSeed.Pf Δ (number z) 0 → AddSeed.Pf Δ (numeralF z 0) 0 →
      AddSeed.Pf Δ (number w) 0 → AddSeed.Pf Δ (number y) 0 →
      AddSeed.Pf Δ (pairF w z y) 0 → Pf Δ (CanHit good 0 z y w) (2^241)

/-- The positive direction of the formula clause for an arbitrary
assignment. Its premises use the same two sets as the scans. -/
def FormulaAnswer (Γ : List (HF.Formula n)) (good : HF.Formula 1) (H S U T D : Fin n) : Prop :=
  ∀ {m} {Δ : List (HF.Formula m)} {g : Fin n → Fin m},
    Force.extend g Γ Δ → ∀ N z x b σ y o,
      AddSeed.Pf Δ (number N) 0 → AddSeed.Pf Δ (number z) 0 →
      AddSeed.Pf Δ (numeralF z 0) 0 → AddSeed.Pf Δ (number x) 0 →
      AddSeed.Pf Δ (number b) 0 → AddSeed.Pf Δ (number y) 0 →
      AddSeed.Pf Δ (number o) 0 → AddSeed.Pf Δ (numeralF o 1) 0 →
      Hit Δ (g S) N z x → Hit Δ (g H) z x b →
      Pf Δ (.mem σ (g U)) 0 → Pf Δ (Assigned good (g T) σ N z y) 0 →
      Pf Δ (sat (g U) (g D) b σ) 0 → Pf Δ (CanHit good 1 x y o) (2^243)

theorem decodeOfFormula (sg : depth good ≤ 1000) (B : Tag.Book Γ G π)
    (paid : Order.closed n adjoinF ∈ Γ)
    (nz : Pf Γ (number z) 0) (zero : AddSeed.Pf Γ (numeralF z 0) 0)
    (nx : Pf Γ (number x) 0) (nb : Pf Γ (number b) 0) (nw : Pf Γ (number w) 0)
    (head : Pf Γ (.mem w (π 2)) 0) (stack : Pf Γ (ordered w ν σ) 0)
    (live : Pf Γ (.mem σ (π 2)) 0) (pos : Pf Γ (sat (π 2) (π 3) b σ) 0)
    (start : HeadAnswer Γ good) (step : FormulaAnswer Γ good H S (π 2) (π 4) (π 3)) :
    Decode Γ good H S x z b w := by
  intro m Δ g e seen o y i no one pt
  obtain ⟨N,nN,N1,gram⟩ := seen.grammar
  have Z := Index.liftNum e zero
  have nZ := Row.MP.numMap e nz
  have nW := Row.MP.numMap e nw
  have beginRow := start e (g z) (g w) y nZ.arithmetic Z nW.arithmetic pt.ny pt.stack
  have st := carry e stack
  rw [Order.renameOrdered] at st
  have assignment := assignedHead sg (B.map e) (DecoderArithmetic.Values.closedMap e paid)
    nZ Z N1 nW (carry e head) st (carry e live) beginRow
  let P := Assigned good (g (π 4)) (g σ) N (g z) y
  have h := Force.addContext Δ P
  have q := Force.comp e h
  have t := carry q pos
  rw [satMap] at t
  have finalRow := step q N (g z) (g x) (g b) (g σ) y o
    (AddSeed.extra P nN) (extra P nZ).arithmetic (AddSeed.extra P Z)
    (Row.MP.numMap q nx).arithmetic (Row.MP.numMap q nb).arithmetic (AddSeed.extra P pt.ny)
    (AddSeed.extra P no) (AddSeed.extra P one) (gram.map h) (seen.emitted.map h)
    (carry q live) (get List.mem_cons_self) t
  exact pad (pt.can (B.basis.map e) sg (finalRow.inlineProof assignment)) (by decide)

end Q5Bounds.Frontend.SetProof.Prepared.Comparison.Root
end
