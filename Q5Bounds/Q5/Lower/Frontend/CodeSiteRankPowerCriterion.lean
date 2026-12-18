import Q5Bounds.Q5.Lower.Frontend.CodeSiteRankPowerEntry
import Q5Bounds.Q5.Lower.Frontend.CodeSiteRankPowerActivate
import Q5Bounds.Q5.Lower.Frontend.CodeSiteRankPowerLaw

/-! # The remaining local recoding criterion for Power Set

Given one small name u, the recoder first selects a regular stage J.
After a subset y is presented it finds, densely, a live representative
in J covered by u. This file supplies the single set of all such names.
-/
noncomputable section
namespace Q5Bounds.Frontend.SetProof.Search.Reflection.Operation.Forward.Joint.Lookup.Listing
open Q5Bounds.Q5.Lower
open LaverWA0 VonNeumannArithmetic
open CodeInduction
open SetArithmetic (rename two)
open GraphKit (depth depth_and depth_ex depth_rename)
open Order.Compose (Hit Goal done level)
open Force (Pf K T Site named get ap pad carry comp)
open Decide
open CodeInduction.ForcedFinish
open private Line.rename_and Line.rename_ex Line.rename_comp
  from Q5Bounds.Q5.Lower.Frontend.CodeLineTheory
variable {n m d h : Nat} {Γ : List (HF.Formula n)} {Δ : List (HF.Formula m)}
  {w : Site n} {f : Fin n → Fin m} {Ω : List (HF.Formula 1)}
  {W κ L b M U x y c p : Fin n} {q : HF.Formula n}
open Measure.Pinned (targetSite)
open Prepared.Bearing.HeadSite (expanded)
open Atoms.EqLogic (activeDepth)
variable {α : Fin 19 → Fin n} {s r t z u v a j : Fin n}

open Force (tr valid edge carryValid carryEdge carryTr N)
open Atoms.EqLogic (eqAt memAt active carryEq)
open Foundation (carryMem)
namespace Power
variable {b : Fin n}

open SetArithmetic (three)
open Order.Compose (sub iffF)
open private Family.readTag from Q5Bounds.Q5.Lower.Frontend.CodeFamilyCleanTag
variable {J : Fin n}
local notation "op" => VonNeumannArithmetic.ordered

open private Line.powersF from Q5Bounds.Q5.Lower.Frontend.CodeRegion
variable {θ : Fin n}

def Local (Γ : List (HF.Formula n)) (w : Site n) (u J : Fin n) : Prop :=
  ∀ {m} {Δ : List (HF.Formula m)} {f : Fin n → Fin m}, Force.extend f Γ Δ →
    ∀ t y, Pf Δ (Force.valid (w.map f) t) 512 → Pf Δ (named (w.map f) y) 512 →
    InclusionTest Δ (w.map f) t y (f u) →
    (∀ {k} {Ξ : List (HF.Formula k)} {g : Fin m → Fin k}, Force.extend g Δ Ξ →
      ∀ q b, Pf Ξ (Force.valid (w.map (g ∘ f)) q) 512 →
        Pf Ξ (edge (w.map (g ∘ f)) q (g t)) (2^245) →
        Pf Ξ (.mem b (g (f J))) (2^244) →
        Pf Ξ (named (w.map (g ∘ f)) b) (2^244) →
        Pf Ξ (coverAt (w.map (g ∘ f)) b (g (f u))) (2^244) →
        Pf Ξ (eqAt (w.map (g ∘ f)) q (g y) b) (2^248) →
        Pf Ξ .bot (2^248+1024)) → Pf Δ .bot (2^249+2^248)

def Recode (Ω : List (HF.Formula 1)) : Prop :=
  ∀ {n} {Γ : List (HF.Formula n)} {α : Fin 19 → Fin n},
    Force.extend α (expanded (target (site Ω))) Γ →
    ∀ {U W M}, Universe Γ α U W M → ∀ u,
    Inside Γ (targetSite α) (α 12) u (57+2^120) →
    (∀ {m} {Δ : List (HF.Formula m)} {f : Fin n → Fin m}, Force.extend f Γ Δ → ∀ θ J,
      Union.Stage Δ (f ∘ α) (f u) θ J →
      Local Δ (targetSite (f ∘ α)) (f u) J → Pf Δ .bot (2^250+96)) →
    Pf Γ .bot (2^250+2^249)

theorem Local.map (r : Local Γ w u J) (i : Force.extend f Γ Δ) :
    Local Δ (w.map f) (f u) (f J) := fun j => r (comp i j)

theorem Filtered.rows (h : Filtered Γ w u J z) (F : CheckRank.Frame Γ θ J)
    (pair : Order.pairLaw n ∈ Γ) (zero : Pf Γ (ex (empty 0)) 512)
    (loc : Local Γ w u J) : Rows Γ w u z := by
  refine ⟨h.compress F.ground.equality,?_⟩
  intro m Δ f i t y vt live inc body
  refine loc i t y vt live inc ?_
  intro k Ξ g j q b vq qt low nb c eq
  have l := comp i j
  have a := (h.map l).activate (b:=b) (F.map l) (Graph.carryPair l pair) (carry l zero)
    low nb c q
  exact body j q b vq qt a eq

open Order.Compose.Joint.Ordinals (headClosed)

theorem produce (paid : closedAtInput rule.sentence ∈ Ω) (build : Recode Ω) :
    Produce Ω := by
  intro n Γ α e U W M h u low go
  refine build e h u low ?_
  intro m Δ f i θ J stage loc
  refine BoundedName.withName plan (powerSlots (targetSite (f ∘ α)) (f u))
    (comp e i) paid (h.map i) stage ?_ ?_
  · intro k Ξ g j z t
    exact (asFilter (targetSite (f ∘ α)) (f u) g t).live (stage.map j).low.ground.equality
  intro k Ξ g j z below t
  have F := stage.map j
  have table := asFilter (targetSite (f ∘ α)) (f u) g t
  exact go (comp i j) z below (table.rows F.low F.pair F.zero (Local.map loc j))

theorem powers (paid : closedAtInput rule.sentence ∈ Ω) (build : Recode Ω) :
    Component Ω Line.powersF :=
  powersOf (produce paid build)

end Power
end Q5Bounds.Frontend.SetProof.Search.Reflection.Operation.Forward.Joint.Lookup.Listing
end
