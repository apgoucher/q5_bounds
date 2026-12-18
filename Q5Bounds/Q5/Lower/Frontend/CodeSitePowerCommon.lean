import Q5Bounds.Q5.Lower.Frontend.CodeSitePowerCommonDecision
import Q5Bounds.Q5.Lower.Frontend.CodeSiteMeasureUpperStages

/-! # A common simultaneous decision request for both power set arguments

The lower and upper levels differ in the locations of the small rank and
its universe.  Neither is mentioned in the request.  We use only the
level containing the rows, the ambient level, and their common order.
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

open private basis from Q5Bounds.Q5.Lower.Frontend.CodeSiteRankDown
open private Union.opening from Q5Bounds.Q5.Lower.Frontend.CodeSiteRankUnionStageCutoff
open private carryBound from Q5Bounds.Q5.Lower.Frontend.CodeSiteRankPowerStages

/-- The available step at an arbitrary extension of the current context. -/
def Dense (Γ : List (HF.Formula n)) (w : Site n) (y : Fin n) : Prop :=
  ∀ {m d} {Δ : List (HF.Formula m)} {f : Fin n → Fin m}, Force.extend f Γ Δ →
    ∀ {r}, Pf Δ (Force.valid (w.map f) r) 512 → ∀ j,
    (∀ {k} {Ξ : List (HF.Formula k)} {g : Fin m → Fin k}, Force.extend g Δ Ξ →
      ∀ s, Pf Ξ (Force.valid (w.map (g ∘ f)) s) 512 →
      Pf Ξ (edge (w.map (g ∘ f)) s (g r)) (2^239) →
      Pf Ξ (settled (w.map (g ∘ f)) (g j) (g (f y)) s) 2068 → Pf Ξ .bot d) →
    Pf Δ .bot (d+40)

theorem step (E : Order.EqEnv Γ) (O : Force.Preorder Γ w) : Dense Γ w y := by
  intro m d Δ f i r vr j go
  exact dense (E.map i) (O.map i) vr j (f y) go

/-- The residual bounded simultaneous meeting problem. The starting
condition is arbitrary. The densely available single step is supplied. -/
def Simultaneous (Ω : List (HF.Formula 1)) : Prop :=
  ∀ {n} {Γ : List (HF.Formula n)} {α : Fin 19 → Fin n},
    Force.extend α (expanded (target (site Ω))) Γ →
    ∀ {θ H u β M t y}, CheckRank.Frame Γ θ H → CheckRank.Frame Γ (α 11) M →
    Order.Frame Γ (α 11) (α 14) (α 15) →
    Pf Γ (.mem θ (α 11)) 24 → Pf Γ (.mem β θ) 24 → Pf Γ (bounded u β) 24 →
    Pf Γ (good θ) 48 → Pf Γ (Force.valid (targetSite α) t) 512 →
    Pf Γ (Force.named (targetSite α) y) 512 → Dense Γ (targetSite α) y →
    Pf Γ (claim (targetSite α) u θ H t y) (2^249+2^247)

private theorem respond
    (D : Foundation.Data Γ (targetSite α)) (O : Force.Preorder Γ (targetSite α))
    (st : Union.Stage Γ α u θ H) (hi : CheckRank.Frame Γ (α 11) M)
    (h : Pf Γ (claim (targetSite α) u θ H t y) (2^249+2^247))
    (go : ∀ {m} {Δ : List (HF.Formula m)} {f : Fin n → Fin m}, Force.extend f Γ Δ →
      ∀ q, Pf Δ (Force.valid (targetSite (f ∘ α)) q) 512 →
        Pf Δ (edge (targetSite (f ∘ α)) q (f t)) 512 →
        Decision Δ (targetSite (f ∘ α)) q (f y) (f u) (f H) →
        Pf Δ .bot (2^248+2048)) :
    Pf Γ .bot (2^249+2^248) := by
  have a := Hit.mk h ((claimSize ..).trans (by decide))
  unfold claim at a
  have i := Union.opening a
  have vq := pad a.opened.left.pf (show 0+24 ≤ 512 by decide)
  have z := go i 0 vq (pad a.opened.right.left.pf (by decide))
    (decision (α:=Fin.succ ∘ α) (D.map i) (O.map i) (st.map i) (hi.map i) vq
      (pad a.opened.right.right.pf (by decide)))
  exact pad (a.elim (p:=.bot) (e:=2^248+2048) (done z) (of_decide_eq_true rfl)) (by decide)

private theorem atQuery (run : Simultaneous Ω)
    (ctx : Force.extend α (expanded (target (site Ω))) Γ)
    (lo : CheckRank.Frame Γ θ H) (hi : CheckRank.Frame Γ (α 11) M)
    (O : Order.Frame Γ (α 11) (α 14) (α 15))
    (lt : Pf Γ (.mem θ (α 11)) 24) (sm : Pf Γ (.mem β θ) 24)
    (bd : Pf Γ (bounded u β) 24) (gh : Pf Γ (good θ) 48)
    (i : Force.extend f Γ Δ) {t y : Fin m}
    (vt : Pf Δ (Force.valid (targetSite (f ∘ α)) t) 512)
    (ly : Pf Δ (Force.named (targetSite (f ∘ α)) y) 512) :
    Pf Δ (claim (targetSite (f ∘ α)) (f u) (f θ) (f H) t y) (2^249+2^247) :=
  run (comp ctx i) (lo.map i) (hi.map i) (O.map i) (carry i lt) (carry i sm)
    (carryBound i bd) (carryGood i gh) vt ly
    (step (lo.map i).ground.equality (Union.preorderAt (comp ctx i)))

theorem lowerHead (run : Simultaneous Ω) : AtHead Ω := by
  intro n Γ α e U W M un u β θ H st lt bd gh m Δ f i t y vt ly go
  have h := atQuery run e st.low un.data.high st.order st.below lt bd gh i vt ly
  exact respond (α:=f ∘ α) (basis (comp e i)) (Union.preorderAt (comp e i))
    (st.map i) (un.data.high.map i) h go

theorem upperHead (run : Simultaneous Ω) : Upper.AtHead Ω := by
  intro n Γ α e U W L M un u β θ H st lt bd gh m Δ f i t y vt ly go
  have h := atQuery run e st.low un.data.high st.order st.below lt bd gh i vt ly
  have B := basis (comp e i)
  have O := Union.preorderAt (comp e i)
  exact respond (α:=f ∘ Upper.index α L) B O
    (st.map i) (un.data.high.map i) h go

end Q5Bounds.Frontend.SetProof.Search.Reflection.Operation.Forward.Joint.Lookup.Listing.Power.Recode.Common
end
