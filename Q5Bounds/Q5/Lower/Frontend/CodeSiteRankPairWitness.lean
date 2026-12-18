import Q5Bounds.Q5.Lower.Frontend.CodeSiteRankPairName
import Q5Bounds.Q5.Lower.Frontend.CodeSiteRankDown

/-! # Two representatives at one refinement

The two witnesses of forced membership in the universe need not show
up at the same condition. Refine first for the left representative,
then for the right one. Descend the first equality to that second
condition before forming the literal pair name.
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
open Decide.CheckSeparation (describe takeTest useFilter carryDescription)
open private Line.rename_and Line.rename_ex Line.rename_comp
  from Q5Bounds.Q5.Lower.Frontend.CodeLineTheory
variable {n m d h : Nat} {Γ : List (HF.Formula n)} {Δ : List (HF.Formula m)}
  {w : Site n} {f : Fin n → Fin m} {Ω : List (HF.Formula 1)}
  {W κ L b M U x y c p : Fin n} {q : HF.Formula n}
open Measure.Pinned (targetSite)
open Prepared.Bearing.HeadSite (expanded)
open Atoms.EqLogic (memAt active)
variable {α : Fin 19 → Fin n} {s r t z u v a j : Fin n}

open private basis from Q5Bounds.Q5.Lower.Frontend.CodeSiteRankDown
open Atoms.EqLogic (eqAt carryEq)
open Foundation (carryMem)
open Force (carryEdge carryValid)

private theorem lowerEq (A : Foundation.Data Γ w)
    (vp : Pf Γ (Force.valid w p) 512) (vt : Pf Γ (Force.valid w t) 512)
    (e : Pf Γ (Force.edge w t p) 512) (b : Pf Γ (eqAt w p x y) 512) :
    Pf Γ (eqAt w t x y) (2^245) := by
  have l := (Force.Laws.here A.order).down (r:=2) (.eq 0 1) p t (two x y)
  exact pad (ap (ap (ap (ap l vp) vt) e) b) (by decide)

private theorem composeEdge (A : Foundation.Data Γ w)
    (vp : Pf Γ (Force.valid w p) 512) (vt : Pf Γ (Force.valid w t) 512)
    (vr : Pf Γ (Force.valid w r) 512) (rt : Pf Γ (Force.edge w r t) 512)
    (tp : Pf Γ (Force.edge w t p) 512) : Pf Γ (Force.edge w r p) (2^245) :=
  pad (Force.join A.order (pad vp (by decide)) (pad vt (by decide)) (pad vr (by decide))
    (pad rt (by decide)) (pad tp (by decide))) (by decide)

attribute [local irreducible] eqAt memAt Force.edge Force.valid
theorem withRepresentatives (e : Force.extend α (expanded (target (site Ω))) Γ)
    (u : Universe Γ α U W M)
    (vp : Pf Γ (Force.valid (targetSite α) p) 512)
    (vt : Pf Γ (Force.valid (targetSite α) t) 512)
    (tp : Pf Γ (Force.edge (targetSite α) t p) 512)
    (hx : Pf Γ (memAt (targetSite α) p x U) (2^245))
    (hy : Pf Γ (memAt (targetSite α) p y U) (2^245))
    (body : ∀ {m} {Δ : List (HF.Formula m)} {f : Fin n → Fin m}, Force.extend f Γ Δ →
      ∀ q a b z, Pf Δ (Force.valid (targetSite (f ∘ α)) q) 512 →
        Pf Δ (Force.edge (targetSite (f ∘ α)) q (f t)) (2^245) →
        Pf Δ (eqAt (targetSite (f ∘ α)) q (f x) a) (2^245) →
        Pf Δ (eqAt (targetSite (f ∘ α)) q (f y) b) (2^245) →
        PairRows Δ a b z → Inside Δ (targetSite (f ∘ α)) (f (α 12)) z (2^225) →
        Pf Δ .bot (2^248+2^247)) : Pf Γ .bot (2^248+2^247+3000) := by
  have A := basis e
  refine pad (Foundation.witness (k:=2^248+2^247+2000) hx vt tp ?_) (by decide)
  intro m Δ f i r a vr rt ac xa
  have B := A.map i
  have rp := composeEdge B (carryValid i vp) (carryValid i vt) vr rt (carryEdge i tp)
  have l := (u.map i).read ac
  refine pad (Foundation.witness (k:=2^248+2^247+1200) (carryMem i hy)
    (pad vr (by decide)) rp ?_) (by decide)
  intro k Θ g j q b vq qr bc yb
  have C := B.map j
  have qt := composeEdge C (carryValid j (carryValid i vt)) (carryValid j vr) vq qr (carryEdge j rt)
  have xq := lowerEq C (carryValid j vr) vq qr (carryEq j xa)
  have u' := (u.map i).map j
  refine withPair (x:=g a) (y:=b) (d:=2^248+2^247) (comp (comp e i) j) u' (l.map j) (u'.read bc) ?_
  intro o Ξ h w z law low
  exact body (f:=h ∘ (g ∘ f)) (comp (comp i j) w) (h q) (h (g a)) (h b) z (carryValid w vq)
    (carryEdge w qt) (carryEq w xq) (pad (carryEq w yb) (by decide)) law low

end Q5Bounds.Frontend.SetProof.Search.Reflection.Operation.Forward.Joint.Lookup.Listing
end
