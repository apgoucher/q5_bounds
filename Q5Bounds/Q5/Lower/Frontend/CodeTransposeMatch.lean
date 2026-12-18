import Q5Bounds.Q5.Lower.Frontend.CodeTransposeOriented
import Q5Bounds.Q5.Lower.Frontend.CodeTransposeRead

/-! # The chosen table is a matching once offsets are single valued
and injective. Only the numerical offset relation enters that hypothesis.
Disjointness of its domain and range follows separately from the formula. -/
noncomputable section
namespace Q5Bounds.Frontend.SetProof.Greatest.Permutation
open Q5Bounds.Q5.Lower
open LaverWA0 VonNeumannArithmetic
open CodeInduction
open GraphKit (depth depth_and depth_ex depth_rename)
open Force (Pf K N get ap pad carry comp)
open SetArithmetic (rename two three)
open Q5Bounds.Frontend.SetProof.Order (extra)
open Order.Compose (Hit iffF)
open Q5Bounds.Choice.SetForcing.Certificate (tripleF)
open Decide.Graph (casesOr)
variable {n m d e : Nat} {Γ : List (HF.Formula n)} {Δ : List (HF.Formula m)}
    {f : Fin n → Fin m} {S τ i j k : Fin n} {A B X : HF.Formula n}

open GraphKit.Orders (coordinateF)
namespace Table
variable {M b c q t : Fin n}

structure AgreementAt (Γ : List (HF.Formula n)) (q t : Fin n) : Prop where
  single : ∀ {τ i j k}, Pf Γ (coordinateF τ) 9200 →
    Pf Γ (offset q t τ i j) 9200 → Pf Γ (offset q t τ i k) 9200 →
    Pf Γ (.eq j k) (2^198)
  injective : ∀ {τ i j k}, Pf Γ (coordinateF τ) 9200 →
    Pf Γ (offset q t τ j i) 9200 → Pf Γ (offset q t τ k i) 9200 →
    Pf Γ (.eq j k) (2^198)

def Agreement (Γ : List (HF.Formula n)) (q t : Fin n) : Prop :=
  ∀ {m} {Δ : List (HF.Formula m)} {f : Fin n → Fin m}, Force.extend f Γ Δ →
    AgreementAt Δ (f q) (f t)

theorem Agreement.map (a : Agreement Γ q t) (h : Force.extend f Γ Δ) :
    Agreement Δ (f q) (f t) := fun r => a (comp h r)

theorem projections (E : Order.EqEnv Γ) (h : Pf Γ (defines S M b c q t) 0)
    (r : Pf Γ (tripleF S τ i j) 0) :
    Pf Γ (.mem τ b) 9200 ∧ Pf Γ (N (.mem τ c)) 9200 ∧
    Pf Γ (coordinateF τ) 9200 ∧ Pf Γ (offset q t τ i j) 9200 := by
  have a := Hit.mk (read E h r) ((depArrow b c q t τ i j).trans (by decide))
  exact ⟨pad a.left.pf (by decide),pad a.right.left.pf (by decide),
    pad a.right.right.left.pf (by decide),pad a.right.right.right.pf (by decide)⟩

theorem edges (E : Order.EqEnv Γ) (irr : Order.closed n noSelf ∈ Γ)
    (h : Pf Γ (defines S M b c q t) 0) (a : AgreementAt Γ q t) : Edges Γ S := by
  refine ⟨?_,?_,?_,?_⟩
  · intro τ i j k u v
    have x := (projections E h u).2.2
    exact a.single x.1 x.2 (projections E h v).2.2.2
  · intro τ i j k u v
    have x := (projections E h u).2.2
    exact a.injective x.1 x.2 (projections E h v).2.2.2
  · intro τ i j k u v
    have x := sides (projections E h u).2.2.2
    have y := sides (projections E h v).2.2.2
    exact pad (noChain irr (pad x (by decide)) (pad y (by decide))) (by decide)
  · intro τ i j u
    have z := Hit.mk (sides (projections E h u).2.2.2) ((depFacts ..).trans (by decide))
    exact ⟨pad z.left.pf (by decide),pad z.right.left.pf (by decide)⟩

theorem oriented (E : Order.EqEnv Γ) (irr : Order.closed n noSelf ∈ Γ)
    (h : Pf Γ (defines S M b c q t) 0) (a : Agreement Γ q t) : Oriented Γ S := by
  intro m Δ f x
  have r := carry x h
  rw [renDefines] at r
  exact edges (E.map x) (x _ irr) r (a x)

theorem swaps (E : Order.EqEnv Γ) (irr : Order.closed n noSelf ∈ Γ)
    (h : Pf Γ (defines S M b c q t) 0) (a : Agreement Γ q t) : Swaps Γ S :=
  Oriented.swaps (oriented E irr h a) E

end Table

end Q5Bounds.Frontend.SetProof.Greatest.Permutation
end
