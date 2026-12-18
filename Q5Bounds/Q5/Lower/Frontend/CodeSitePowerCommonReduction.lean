import Q5Bounds.Q5.Lower.Frontend.CodeSitePowerCommonArrive

/-! # The remaining indexed return problem

The caller chooses the starting condition and the actual name y.
The history construction chooses a coordinate and returns a single
condition meeting the corresponding ordinal-indexed dense predicates.
-/
noncomputable section
namespace Q5Bounds.Frontend.SetProof.Search.Reflection.Operation.Forward.Joint.Lookup.Listing.Power.Recode.Common
open Q5Bounds.Q5.Lower
open LaverWA0 VonNeumannArithmetic
open CodeInduction CodeInduction.ForcedFinish
open SetArithmetic (rename two three)
open GraphKit (depth depth_and depth_ex depth_rename)
open Order.Compose (Hit Goal done bounded)
open Force (Pf K Site get ap pad carry comp edge carryEdge carryValid)
open Atoms.EqLogic (eqAt memAt carryEq carryActive)
open Foundation (carryMem)
open Decide
open Measure.Pinned (targetSite)
open Prepared.Bearing.HeadSite (expanded)
variable {n m d e : Nat} {Γ : List (HF.Formula n)} {Δ : List (HF.Formula m)}
  {w : Site n} {f : Fin n → Fin m} {Ω : List (HF.Formula 1)}
  {U W M x y c p j q a l H s t r v u θ β : Fin n} {α : Fin 19 → Fin n}
local notation "op" => VonNeumannArithmetic.ordered

open Order.Compose (small)
open Transversal (assigned assignedMap assignedSize)
open private Line.rename_and Line.rename_ex Line.rename_comp
  from Q5Bounds.Q5.Lower.Frontend.CodeLineTheory
open private Union.opening from Q5Bounds.Q5.Lower.Frontend.CodeSiteRankUnionStageCutoff
variable {b g z h i σ j' : Fin n}

open Greatest.Permutation.Mixed (carryLaw)

def DenseIndices (Γ : List (HF.Formula n)) (w : Site n) (u y : Fin n) : Prop :=
  ∀ {m d} {Δ : List (HF.Formula m)} {f : Fin n → Fin m}, Force.extend f Γ Δ →
    ∀ {r}, Pf Δ (Force.valid (w.map f) r) 512 → ∀ σ i,
    (∀ {k} {Ξ : List (HF.Formula k)} {g : Fin m → Fin k}, Force.extend g Δ Ξ →
      ∀ s, Pf Ξ (Force.valid (w.map (g ∘ f)) s) 512 →
      Pf Ξ (edge (w.map (g ∘ f)) s (g r)) (2^239) →
      Pf Ξ (ready (w.map (g ∘ f)) (g (f u)) (g σ) (g (f y)) (g i) s) 10 →
      Pf Ξ .bot d) → Pf Δ .bot (d+32)

theorem indices (O : Force.Preorder Γ w) : DenseIndices Γ w u y :=
  by
    intro m d Δ f k r v σ i go
    exact denseIndex (O.map k) v (f u) σ (f y) i go

/-- The refinement, the head above it, and the index length are provided
together before the consumer asks about a particular ground row. -/
def Answer (Γ : List (HF.Formula n)) (w : Site n) (u H t y : Fin n) (d : Nat) : Prop :=
  ∀ {m} {Δ : List (HF.Formula m)} {f : Fin n → Fin m}, Force.extend f Γ Δ →
    ∀ σ q z, Pf Δ (edge (w.map f) q (f t)) 512 →
    Result Δ (w.map f) (f u) (f H) σ (f y) q z → Pf Δ .bot d

theorem Answer.map (A : Answer Γ w u H t y d) (j : Force.extend f Γ Δ) :
    Answer Δ (w.map f) (f u) (f H) (f t) (f y) d :=
  by
    intro o Ξ g k σ q z qt R
    exact A (comp j k) σ q z qt R

def IndexedReturn (Ω : List (HF.Formula 1)) : Prop :=
  ∀ {n} {Γ : List (HF.Formula n)} {α : Fin 19 → Fin n},
    Force.extend α (expanded (target (site Ω))) Γ →
    ∀ {θ H u β M t y}, Region Γ (targetSite α) θ H (α 11) M →
    Order.closed n Order.Change.law ∈ Γ → Order.closed n LowTag.law ∈ Γ →
    Pf Γ (.mem β θ) 24 → Pf Γ (bounded u β) 24 → Pf Γ (good θ) 48 →
    Pf Γ (Force.valid (targetSite α) t) 512 → Pf Γ (Force.named (targetSite α) y) 512 →
    DenseIndices Γ (targetSite α) u y →
    Answer Γ (targetSite α) u H t y (2^248+1) → Pf Γ .bot (2^248+2^247)

theorem predensity (run : IndexedReturn Ω) : Predensity Ω := by
  intro n Γ α e θ H u β M t y lo hi o lt b bd gh vt ly D
  obtain ⟨Z,law⟩ := registered e lo hi o lt
  have pj := Union.projectionLaw e
  have O := Union.preorderAt e
  let P := predense (targetSite α) u θ H t y
  have k := Force.addContext Γ (P.imp .bot)
  have bound := carry k bd
  rw [Order.Compose.renBounded] at bound
  have z := run (comp e k) (Z.map k) (carryLaw k law)
    (DecoderArithmetic.Values.closedMap k pj) (carry k b) bound (carryGood k gh)
    (carryValid k vt) (Order.extra (P.imp .bot) ly) (indices (O.map k)) (by
      intro m Δ f l σ q z qt R
      have i : Force.extend f Γ Δ := comp k l
      have no : Pf Δ (rename f (P.imp .bot)) 0 := get (l _ List.mem_cons_self)
      simp only [P,rename,predenseMap] at no
      have h := R.arrive (Z.map i) (carryLaw i law) (DecoderArithmetic.Values.closedMap i pj)
        (O.map i) (Dense.map D i) qt
      exact ap no h)
  apply z.impI.classical.enlarge _ (by decide)
  have := predenseSize (targetSite α) u θ H t y
  simp only [P,price,K,depth]
  omega

end Q5Bounds.Frontend.SetProof.Search.Reflection.Operation.Forward.Joint.Lookup.Listing.Power.Recode.Common
end
