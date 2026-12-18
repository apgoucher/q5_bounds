import Q5Bounds.Q5.Lower.Frontend.ForcingGraphTuple

/-! # Transfer at the literal representatives of a tuple of stored edges -/
noncomputable section
namespace Q5Bounds.Frontend.SetProof.GraphCollect.Stored
open Q5Bounds.Q5 Q5Bounds.Q5.Lower
open LaverWA0 YesMetaZFC.Logic YesMetaZFC.Logic.FirstOrder
open CutoffCompactness ScopeCalculus MoveLive
open Source (Deduction)
open Source.Forcing.Realize.Critical
open CodeInduction CodeInduction.Quot
open RawAccessibleNames (guard)
open Proof
open RawUnion (Idx)
open Graph (C up litRank)
open Compose (atRaw rConj rIff rImp rEp)
open GraphKit (ambient depth)
open ForcedFinish.Link.Accept.Natural (ambientCost)
open ForcedFinish.Link (both quantified)
open VonNeumannArithmetic (ordered entry)
open SetArithmetic (three)
open Force (K Pf)
variable {F : Ctx} {Γ : Assumptions F} {G : Ctx} {k d e n : Nat}
  {x y z u v w t p a b : Idx F} {g : C F}

open Source.Forcing.Realize (tests)
open GraphKit (Clause standard ambientTest)
open GraphSetup (names)
variable {ι : VariableRenaming names F}

open private sourceLive from Q5Bounds.Q5.Lower.Frontend.ForcingGraphFunctionCompare
open private rawParts from Q5Bounds.Q5.Lower.Frontend.ForcingGraphEdgeBackRow
open private fwd from Q5Bounds.Q5.Lower.Frontend.CodeCoordOrder

private theorem bridge {X Y U V : Form F}
    (x : formulaRank X ≤ 2400) (y : formulaRank Y ≤ 2400)
    (_u : formulaRank U ≤ 2400) (_v : formulaRank V ≤ 2400)
    (left : D Γ (X.imp U) 37200) (middle : D Γ (U.imp V) 31000)
    (right : D Γ (V.imp Y) 37200) : D Γ (X.imp Y) 37500 := by
  have t := (((right.weaken X).mp ((middle.weaken X).mp
    ((left.weaken X).mp (Deduction.hyp .here)))).intro)
  apply t.enlarge _ (by decide)
  simp only [formulaRank,K]; omega

/-- There is no requirement that a chosen quotient representative be
literally small. The raw row contains an edge at equivalent names. -/
theorem along (P : HF.Formula n) (arity : n ≤ 6) (size : depth P ≤ 580)
    (hc : ambientTest P ∈ standard requests)
    (w : Moves Γ (ι .here) a d) (hd : d ≤ 100)
    (s : TestScope Γ ι (112+d)) (x y : Fin n → Idx F)
    (hx : ∀ i, H Γ (x i) 30100) (hy : ∀ i, H Γ (y i) 30100)
    (rows : ∀ i, ∃ u v, D Γ (raw (ι .here) a (x i) (y i) u v) 30000) :
    D Γ ((ambient P (nm ∘ x)).imp (ambient P (nm ∘ y))) 37500 ∧
    D Γ ((ambient P (nm ∘ y)).imp (ambient P (nm ∘ x))) 37500 := by
  choose u v r using rows
  have hu := fun i => sourceLive w hd (r i)
  have pair := fun i => rawParts (r i)
  have h₁ := changeNames w.l (d:=30100) (by omega) P size x u hx hu
    (fun i => (pair i).2.2.1)
  have h₂ := changeNames w.l (d:=30100) (by omega) P size y v hy
    (fun i => (pair i).2.1) (fun i => (pair i).2.2.2)
  have eq := ambientAtScope s P hc (nm ∘ u) (nm ∘ v) (fun i => (pair i).1)
  rw [Line.read_ambient,Line.read_ambient] at eq
  have cost (σ : Fin n → Idx F) : formulaRank (ambient P (nm ∘ σ)) ≤ 2400 :=
    (ambientCost ..).trans (by omega)
  refine ⟨bridge (cost x) (cost y) (cost u) (cost v) h₁.1
    ((fwd eq).enlarge ?_ (by omega)) h₂.2,
    bridge (cost y) (cost x) (cost v) (cost u) h₂.1
    (eq.backward.enlarge ?_ (by omega)) h₁.2⟩ <;>
    have := cost u <;> have := cost v <;> simp only [formulaRank,K] <;> omega

end Q5Bounds.Frontend.SetProof.GraphCollect.Stored
end
