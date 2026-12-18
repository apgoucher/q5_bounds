import Q5Bounds.Q5.Lower.Frontend.CodeSiteRankUnionSpec
import Q5Bounds.Q5.Lower.Frontend.CodeSiteRankUnionPreorder
import Q5Bounds.Q5.Lower.Frontend.CodeSetActive

/-! # A selector for one listed family

Only two local properties of the selector name are required. For each
active two-edge path in the family, a refinement activates a selected
point belonging to that row. At a single condition, two active points
of the selector belonging to that row must agree if members of the
family are disjoint there. Both clauses refer to the very same name.
The name is fixed before the disjointness or nonemptiness tests. -/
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
open Decide.CheckSeparation (describe takeTest useFilter carryDescription)
open private Line.rename_and Line.rename_ex Line.rename_comp
  from Q5Bounds.Q5.Lower.Frontend.CodeLineTheory
variable {n m d h : Nat} {Γ : List (HF.Formula n)} {Δ : List (HF.Formula m)}
  {w : Site n} {f : Fin n → Fin m} {Ω : List (HF.Formula 1)}
  {W κ L b M U x y c p : Fin n} {q : HF.Formula n}

open Prepared.Tag
open Prepared.Bearing.HeadSite (expanded)
open Measure.Pinned (targetSite)
open Force (Bundle tr)
open private Line.downF Line.powersF Line.commonF Line.omegaF
  from Q5Bounds.Q5.Lower.Frontend.CodeRegion

open Force (valid edge carryValid carryEdge N)
open Atoms.EqLogic (eqAt memAt carryEq)
open SetArithmetic (three)
variable {s r t z u v a b j : Fin n} {α : Fin 19 → Fin n}

open Foundation (carryMem)
open Atoms.EqLogic (carryActive)
open Force (carryTr)
open private atomicAt targetMap from Q5Bounds.Q5.Lower.Frontend.CodeSiteRankTrans
open private lower basis from Q5Bounds.Q5.Lower.Frontend.CodeSiteRankDown

namespace Transversal
variable {A B C X Y Z : Fin n}

def full : HF.Formula 2 := .all (.imp (.mem 0 2) (.imp (.mem 0 1) (Core.inside 2 (.mem 0 1))))
def dis : HF.Formula 2 := .all (.imp (.mem 0 2) (.imp (.mem 0 1)
  (.all (.imp (.mem 0 3) (.imp (.mem 0 2)
  (.all (.imp (.mem 0 4) (.imp (.mem 0 2) (.imp (.mem 0 1) (.eq 2 1))))))))))
def alone : HF.Formula 5 :=
  .all (.imp (.mem 0 5) (.imp (.mem 0 2) (.imp (.mem 0 3) (.eq 0 1))))
def point : HF.Formula 5 := andF (.mem 0 1) (andF (.mem 0 2) alone)
def meets : HF.Formula 3 :=
  .all (.imp (.mem 0 3) (.imp (.mem 0 2) (Core.inside 3 point)))

theorem form : closedAt WholenessProof.choiceFormula =
    .all (.imp (.mem 0 1) (.imp full (.imp dis (Core.inside 1 meets)))) := rfl

/-- This is the only use of the disjointness hypothesis. -/
def Separate (Γ : List (HF.Formula n)) (w : Site n) (L B p : Fin n) : Prop :=
  ∀ {m} {Δ : List (HF.Formula m)} {f : Fin n → Fin m}, Force.extend f Γ Δ →
    ∀ x y z, Inside Δ (w.map f) (f L) x (2^243) → Inside Δ (w.map f) (f L) y (2^243) →
    Inside Δ (w.map f) (f L) z (2^243) →
    Pf Δ (memAt (w.map f) (f p) x (f B)) (2^247) → Pf Δ (memAt (w.map f) (f p) y (f B)) (2^247) →
    Pf Δ (memAt (w.map f) (f p) z x) (2^247) → Pf Δ (memAt (w.map f) (f p) z y) (2^247) →
    Pf Δ (eqAt (w.map f) (f p) x y) (2^248)

structure Picks (Γ : List (HF.Formula n)) (w : Site n) (L B C : Fin n) : Prop where
  hit : ∀ {m} {Δ : List (HF.Formula m)} {f : Fin n → Fin m}, Force.extend f Γ Δ →
    ∀ p x t, Pf Δ (Force.valid (w.map f) p) 512 →
    Pf Δ (Atoms.EqLogic.active (w.map f) p x (f B)) (2^246) →
    Pf Δ (Atoms.EqLogic.active (w.map f) p t x) 512 →
    ∀ {d : Nat}, (∀ {l} {Ξ : List (HF.Formula l)} {g : Fin m → Fin l},
      Force.extend g Δ Ξ → ∀ q y, Pf Ξ (Force.valid (w.map (g ∘ f)) q) 512 →
      Pf Ξ (Force.edge (w.map (g ∘ f)) q (g p)) 512 →
      Inside Ξ (w.map (g ∘ f)) (g (f L)) y (2^243) →
      Pf Ξ (memAt (w.map (g ∘ f)) q y (g x)) (2^246) →
      Pf Ξ (Atoms.EqLogic.active (w.map (g ∘ f)) q y (g (f C))) 512 →
      Pf Ξ .bot d) → Pf Δ .bot (d+2^249)
  compare : ∀ {m} {Δ : List (HF.Formula m)} {f : Fin n → Fin m}, Force.extend f Γ Δ →
    ∀ p x y z, Pf Δ (Force.valid (w.map f) p) 512 → Separate Δ (w.map f) (f L) (f B) p →
      Pf Δ (Atoms.EqLogic.active (w.map f) p x (f B)) (2^247) →
      Pf Δ (memAt (w.map f) p y x) (2^247) → Pf Δ (Atoms.EqLogic.active (w.map f) p y (f C)) (2^247) →
      Pf Δ (memAt (w.map f) p z x) (2^247) → Pf Δ (Atoms.EqLogic.active (w.map f) p z (f C)) 512 →
      Pf Δ (eqAt (w.map f) p z y) (2^249)

theorem Picks.map (s : Picks Γ w L B C) (i : Force.extend f Γ Δ) :
    Picks Δ (w.map f) (f L) (f B) (f C) :=
  ⟨fun j => s.hit (comp i j),fun j => s.compare (comp i j)⟩

def Produce (Ω : List (HF.Formula 1)) : Prop :=
  ∀ {n} {Γ : List (HF.Formula n)} {α : Fin 19 → Fin n},
    Force.extend α (expanded (target (site Ω))) Γ →
    ∀ {U W M}, Universe Γ α U W M → ∀ B,
    Inside Γ (targetSite α) (α 12) B (57+2^120) →
    (∀ {m} {Δ : List (HF.Formula m)} {f : Fin n → Fin m}, Force.extend f Γ Δ → ∀ C,
      Inside Δ (targetSite (f ∘ α)) (f (α 12)) C (2^243) →
      Picks Δ (targetSite (f ∘ α)) (f (α 12)) (f B) C →
      Pf Δ .bot (2^251)) → Pf Γ .bot (2^251+2^250)

end Transversal

end Q5Bounds.Frontend.SetProof.Search.Reflection.Operation.Forward.Joint.Lookup.Listing
end
