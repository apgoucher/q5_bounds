import Q5Bounds.Q5.Lower.Frontend.CodeTransposeMoveCandidate

/-! # Assembling the total offset graph

Separation produces a candidate relation on codes in the upper level.
Establish its admissibility once, then cite it at height zero while
applying induction at the coordinate. The existential conclusion uses
the same relation for admissibility and for all the output witnesses.
-/
noncomputable section
namespace Q5Bounds.Frontend.SetProof.Greatest.Permutation.Mixed
open Q5Bounds.Q5.Lower
open LaverWA0 VonNeumannArithmetic
open CodeInduction
open Force (Pf K N get ap pad carry comp)
open GraphKit (depth depth_and depth_ex depth_rename)
open GraphKit.Orders (coordinateF dep_coord)
open SetArithmetic (rename)
open Q5Bounds.Frontend.SetProof.Order (extra EqEnv)
open Order.Compose (Hit Goal done iffF renCoord)
open Q5Bounds.Choice.SetForcing.Certificate (tripleF)
open Decide
open private Line.rename_and Line.rename_ex from Q5Bounds.Q5.Lower.Frontend.CodeLineTheory

variable {n m d : Nat} {Γ : List (HF.Formula n)} {Δ : List (HF.Formula m)}
  {f : Fin n → Fin m} {M S b c p t τ β G i j : Fin n}

theorem totalAtOfAdvance (l : Order.closed n inductionRule.sentence ∈ Γ)
    (co : Pf Γ (coordinateF τ) 0) (g : Pf Γ (Table.admissible G τ β) 0)
    (step : Advance Γ G τ) : Pf Γ (totalAt τ β) (2^211+36) := by
  have a := initialByInduction l co step
  have w : Goal Γ (totalAt τ β) (2^211+36) := by
    refine Goal.witness G (d:=2^211+24) ?_
    rw [Line.rename_and,Table.renAdm]
    exact (done g).leftRight (done a)
  exact w ((totalSize ..).trans (by decide))

theorem totals (high : CheckRank.Frame Γ b M)
    (c : Order.closed n candidateRule.sentence ∈ Γ)
    (l : Order.closed n inductionRule.sentence ∈ Γ)
    (adm : ∀ {m} {Δ : List (HF.Formula m)} {f : Fin n → Fin m}, Force.extend f Γ Δ →
      ∀ τ β E, Pf Δ (.mem τ (f b)) 0 → Pf Δ (coordinateF τ) 0 → Pf Δ (.mem β τ) 24 →
        Candidate Δ E τ β → Pf Δ (Table.admissible E τ β) (2^201))
    (body : ∀ {m} {Δ : List (HF.Formula m)} {f : Fin n → Fin m}, Force.extend f Γ Δ →
      ∀ τ β E, Pf Δ (.mem τ (f b)) 0 → Pf Δ (coordinateF τ) 0 → Pf Δ (.mem β τ) 24 →
        Candidate Δ E τ β → Pf Δ (Table.admissible E τ β) 0 → Advance Δ E τ) :
    Totals Γ b := by
  intro m Δ f i τ β hi co lt
  refine pad (withCandidate (Q:=totalAt τ β) (d:=2^212) (high.map i) hi
    (i _ c) β ((totalSize ..).trans (by decide)) ?_) (by decide)
  intro k Θ j v E w
  let u := comp i v
  have co' := carry v co
  rw [renCoord] at co'
  have g := adm u (j τ) (j β) E (carry v hi) co' (carry v lt) w
  let P := Table.admissible E (j τ) (j β)
  let a := plusHyp Θ P
  have h : Pf (P :: Θ) P 0 := get List.mem_cons_self
  have step : Advance (P :: Θ) E (j τ) := body (comp u a) (j τ) (j β) E (extra P (carry v hi)) (extra P co')
    (extra P (carry v lt)) (w.map a) h
  have r := totalAtOfAdvance ((comp u a) _ l) (extra P co') h step
  rw [renTotal]
  exact pad (cite g ((Table.depGraph ..).le.trans (by decide))
    ((totalSize ..).trans (by decide)) r) (by decide)

end Q5Bounds.Frontend.SetProof.Greatest.Permutation.Mixed
end
