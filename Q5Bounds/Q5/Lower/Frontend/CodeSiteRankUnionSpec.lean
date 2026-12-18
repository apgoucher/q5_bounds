import Q5Bounds.Q5.Lower.Frontend.CodeSiteRankCommon
import Q5Bounds.Q5.Lower.Frontend.CodeSitePureLogic

/-! # The common contract for the two-step union name -/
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

namespace Union
open Atoms.EqLogic (active)

/-- The two literal entries must be active at a single condition. -/
def Compress (Γ : List (HF.Formula n)) (w : Site n) (u z : Fin n) : Prop :=
  ∀ {m} {Δ : List (HF.Formula m)} {f : Fin n → Fin m}, Force.extend f Γ Δ →
    ∀ t v a, Pf Δ (Force.valid (w.map f) t) 512 →
      Pf Δ (Atoms.EqLogic.active (w.map f) t v (f u)) 512 → Pf Δ (Atoms.EqLogic.active (w.map f) t a v) 512 →
      Pf Δ (Atoms.EqLogic.active (w.map f) t a (f z)) (2^243)

def Expand (Γ : List (HF.Formula n)) (w : Site n) (u z : Fin n) : Prop :=
  ∀ {m} {Δ : List (HF.Formula m)} {f : Fin n → Fin m}, Force.extend f Γ Δ →
    ∀ t a, Pf Δ (Force.valid (w.map f) t) 512 → Pf Δ (Atoms.EqLogic.active (w.map f) t a (f z)) 512 →
    ∀ {d : Nat}, (∀ {k} {Ξ : List (HF.Formula k)} {g : Fin m → Fin k}, Force.extend g Δ Ξ →
      ∀ v, Pf Ξ (Atoms.EqLogic.active (w.map (g ∘ f)) (g t) v (g (f u))) 512 →
        Pf Ξ (Atoms.EqLogic.active (w.map (g ∘ f)) (g t) (g a) v) 512 → Pf Ξ .bot d) →
      Pf Δ .bot (d+2^243)

theorem Compress.map (p : Compress Γ w u z) (i : Force.extend f Γ Δ) :
    Compress Δ (w.map f) (f u) (f z) := fun j => p (comp i j)

theorem Expand.map (p : Expand Γ w u z) (i : Force.extend f Γ Δ) :
    Expand Δ (w.map f) (f u) (f z) := fun j => p (comp i j)

def query : HF.Formula 3 := Core.inside 2 (andF (.mem 0 2) (.mem 1 0))
def claim : HF.Formula 3 := Common.union 2 1 0

def Produce (Ω : List (HF.Formula 1)) : Prop :=
  ∀ {n} {Γ : List (HF.Formula n)} {α : Fin 19 → Fin n},
    Force.extend α (expanded (target (site Ω))) Γ →
    ∀ {U W M}, Universe Γ α U W M → ∀ p x u,
    Pf Γ (Force.valid (targetSite α) p) 512 → Pf Γ (eqAt (targetSite α) p x u) 512 →
    Inside Γ (targetSite α) (α 12) u (57+2^120) →
    (∀ {m} {Δ : List (HF.Formula m)} {f : Fin n → Fin m}, Force.extend f Γ Δ → ∀ z,
      Inside Δ (targetSite (f ∘ α)) (f (α 12)) z (2^243) →
      Pf Δ (tr (targetSite (f ∘ α)) (f p) (Fin.cases z (two (f x) (f U))) claim) (2^249) →
      Pf Δ .bot (2^249+2^247)) → Pf Γ .bot (2^249+2^248)

end Union

end Q5Bounds.Frontend.SetProof.Search.Reflection.Operation.Forward.Joint.Lookup.Listing
end
