import Q5Bounds.Q5.Lower.Frontend.CodeDecoderArithmeticSplit
import Q5Bounds.Q5.Lower.Frontend.CodeAddSeed

/-! # The empty numeral is available before the decoder starts

Open the existing empty set once. The zero argument in AddSeed puts
this set in an arbitrary inductive set by identifying it with the
empty member of that set. Pair its number proof with the original
emptiness proof and reuse the same slot to close the existential.
This costs 160 for numericality, 24 for conjunction, 12 for introduction
and 48 for elimination. Supply the closed set facts at setup, then use
the resulting sentence as an ordinary background fact in the parser.
-/
noncomputable section
namespace Q5Bounds.Frontend.SetProof.DecoderArithmetic
open Q5Bounds.Q5.Lower
open LaverWA0 VonNeumannArithmetic
open CodeInduction
open Source.Forcing.Arithmetic (prodF)
open Source.Forcing.Arithmetic.Test (numeralF pairF)
open Source.Forcing.Arithmetic.Test.Definable (Term Formula lift up)
open SetArithmetic (rename two)
open GraphKit (depth depth_and depth_rename depth_ex)
open private Line.rename_ex Line.rename_and Line.rename_prod Line.rename_pair Line.rename_comp
  Line.rename_number from Q5Bounds.Q5.Lower.Frontend.CodeLineTheory

variable {n m k d e : Nat} {Γ : List (HF.Formula n)}
    {ρ : Fin m → Fin n} {x y z : Fin n} {s t : Term m}
    {p q : HF.Formula n}

open Source.Forcing.Realize.Critical.Local.Vacant (emptySet emptyAtSetup)
open CodeInduction.ForcedFinish (start)
open GroundMatrix.Terms.Addition (Fact)

theorem originProof (a : AddSeed.Env Γ) (h : AddSeed.Pf Γ (ex (empty 0)) 0) :
    AddSeed.Pf Γ (ex (andF (number 0) (empty 0))) 244 := by
  let Ξ := empty (0 : Fin (n+1)) :: Γ.map (rename Fin.succ)
  have b : AddSeed.Pf Ξ (empty 0) 0 := AddSeed.get List.mem_cons_self
  have t := (a.next _).zero b
  have both := t.andI b (of_decide_eq_true rfl)
  exact h.exE (both.exFresh (of_decide_eq_true rfl))
    (of_decide_eq_true rfl) (of_decide_eq_true rfl)

theorem originAtSetup : Fact start origin (14150+244) := by
  have s : Supply start Fin.elim0 (emptySet :: AddSeed.theory) AddSeed.K 14150 := by
    refine ⟨fun i => i.elim0,?_⟩
    intro u hu
    rcases List.mem_cons.mp hu with rfl | hu
    · exact emptyAtSetup.enlarge (by decide) (by decide)
    exact AddSeed.supply.facts u hu
  have h : AddSeed.Pf (emptySet :: AddSeed.theory) origin 244 :=
    originProof (AddSeed.env.push _) (AddSeed.get List.mem_cons_self)
  exact h.transport le_rfl s

variable {Λ : List (HF.Formula 1)}

theorem originBackground (b : Background Λ) :
    Background (closedAtInput origin :: Λ) :=
  b.consClosed originAtSetup (by decide) (by decide)

theorem parseWithOrigin (e : closedAtInput origin ∈ Λ)
    (h : Closed (Prepared.inputs Λ) unpair)
    (l : Closed (Prepared.inputs Λ) reflexive) :
    D (Prepared.inputs Λ) (Prepared.telescope 1 3 Prepared.parsed) Prepared.stageCost :=
  parse h l ((Deriv.hyp (.tail _ (.tail _ e))).enlarge (Nat.zero_le _) (Nat.zero_le _))

end Q5Bounds.Frontend.SetProof.DecoderArithmetic
end
