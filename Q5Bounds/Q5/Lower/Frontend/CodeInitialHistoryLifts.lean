import Q5Bounds.Q5.Lower.Frontend.CodeInitialHistoryReply

/-! # Projection and lifting operations used for old histories -/
set_option pp.maxSteps 1800
noncomputable section
namespace Q5Bounds.Frontend.SetProof.GraphCollect.Assemble.Gap.Early.Index.DC.Exclusion.PathName.Enumeration
open Q5Bounds.Q5 Q5Bounds.Q5.Lower
open LaverWA0 VonNeumannArithmetic
open CodeInduction CodeInduction.ForcedFinish
open SetArithmetic (rename three two)
open Force (Pf K Site pad get ap carry comp checkAt edge carryEdge carryValid)
open DC.First
open GraphKit (depth depth_and depth_ex depth_rename)
open Order.Compose (Hit Goal done)
open HeadForcing
open HeadForcing.Dependent (History Link)
open HeadForcing.Dependent.Transition
open Decide (carryCheck)
open Decide.Graph (carryPair)
open Atoms.EqLogic (active memAt eqAt)
open GroundRules (Ready Rule)
variable {n m d e : Nat} {Γ : List (HF.Formula n)} {Δ : List (HF.Formula m)}
  {w : Site n} {f : Fin n → Fin m}
  {S Y F E σ p q r z c a i b u x y j H t v : Fin n}
local notation "op" => VonNeumannArithmetic.ordered

open GraphKit.Orders (cutF)
variable {κ : Fin n} {W : Site n}

structure Ramps (Γ : List (HF.Formula n)) (w W : Site n) (κ : Fin n) : Prop where
  early : ∀ {m} {Δ : List (HF.Formula m)} {f : Fin n → Fin m}, Force.extend f Γ Δ →
    ∀ x, Pf Δ (Force.valid (w.map f) x) 512 → Pf Δ (Force.valid (W.map f) x) (2^246)
  both : ∀ {m} {Δ : List (HF.Formula m)} {f : Fin n → Fin m}, Force.extend f Γ Δ →
    ∀ x y, Pf Δ (Force.valid (w.map f) x) 512 → Pf Δ (Force.valid (w.map f) y) 512 →
    Pf Δ (edge (w.map f) x y) (2^245) → Pf Δ (edge (W.map f) x y) (2^246)
  down : ∀ {m} {Δ : List (HF.Formula m)} {f : Fin n → Fin m}, Force.extend f Γ Δ →
    ∀ r p d, Pf Δ (Force.valid (W.map f) r) 512 → Pf Δ (Force.valid (w.map f) p) 512 →
    Pf Δ (edge (W.map f) r p) (2^245) →
    (∀ {l} {Ξ : List (HF.Formula l)} {g : Fin m → Fin l}, Force.extend g Δ Ξ → ∀ h,
      Pf Ξ (Force.valid ((w.map f).map g) h) 512 → Pf Ξ (cutF (g r) (g (f κ)) h) 512 →
      Pf Ξ (edge ((w.map f).map g) h (g p)) (2^245) → Pf Ξ .bot d) →
    Pf Δ .bot (max d (2^247)+2^243)
  rise : ∀ {m} {Δ : List (HF.Formula m)} {f : Fin n → Fin m}, Force.extend f Γ Δ →
    ∀ z a h d, Pf Δ (Force.valid (W.map f) z) 512 → Pf Δ (Force.valid (w.map f) a) 512 →
    Pf Δ (cutF z (f κ) a) 512 → Pf Δ (Force.valid (w.map f) h) 512 →
    Pf Δ (edge (w.map f) h a) (2^245) →
    (∀ {l} {Ξ : List (HF.Formula l)} {g : Fin m → Fin l}, Force.extend g Δ Ξ → ∀ r,
      Pf Ξ (Force.valid ((W.map f).map g) r) 512 → Pf Ξ (edge ((W.map f).map g) r (g z)) (2^245) →
      Pf Ξ (edge ((W.map f).map g) r (g h)) (2^245) → Pf Ξ .bot d) →
    Pf Δ .bot (max d (2^247)+2^243)

theorem Ramps.map (t : Ramps Γ w W κ) (j : Force.extend f Γ Δ) :
    Ramps Δ (w.map f) (W.map f) (f κ) :=
  ⟨fun l => t.early (comp j l),fun l => t.both (comp j l),
   fun l => t.down (comp j l),fun l => t.rise (comp j l)⟩

private theorem stay : Force.extend id Γ Γ := Atoms.EqLogic.keep fun _ h => h

theorem Ramps.up (t : Ramps Γ w W κ) (v : Pf Γ (Force.valid w x) 512) :
    Pf Γ (Force.valid W x) (2^246) := t.early stay x v

theorem Ramps.edgeUp (t : Ramps Γ w W κ) (vx : Pf Γ (Force.valid w x) 512)
    (vy : Pf Γ (Force.valid w y) 512) (e : Pf Γ (edge w x y) (2^245)) :
    Pf Γ (edge W x y) (2^246) := t.both stay x y vx vy e

theorem Ramps.project (t : Ramps Γ w W κ) (vr : Pf Γ (Force.valid W r) 512)
    (vp : Pf Γ (Force.valid w p) 512) (rp : Pf Γ (edge W r p) (2^245))
    (go : ∀ {m} {Δ : List (HF.Formula m)} {f : Fin n → Fin m}, Force.extend f Γ Δ →
      ∀ h, Pf Δ (Force.valid (w.map f) h) 512 → Pf Δ (cutF (f r) (f κ) h) 512 →
      Pf Δ (edge (w.map f) h (f p)) (2^245) → Pf Δ .bot d) :
    Pf Γ .bot (max d (2^247)+2^243) := t.down stay r p d vr vp rp go

theorem Ramps.lift {h : Fin n} (t : Ramps Γ w W κ) (vz : Pf Γ (Force.valid W z) 512)
    (va : Pf Γ (Force.valid w a) 512) (cut : Pf Γ (cutF z κ a) 512)
    (vh : Pf Γ (Force.valid w h) 512) (ha : Pf Γ (edge w h a) (2^245))
    (go : ∀ {m} {Δ : List (HF.Formula m)} {f : Fin n → Fin m}, Force.extend f Γ Δ →
      ∀ r, Pf Δ (Force.valid (W.map f) r) 512 → Pf Δ (edge (W.map f) r (f z)) (2^245) →
      Pf Δ (edge (W.map f) r (f h)) (2^245) → Pf Δ .bot d) :
    Pf Γ .bot (max d (2^247)+2^243) := t.rise stay z a h d vz va cut vh ha go
end Q5Bounds.Frontend.SetProof.GraphCollect.Assemble.Gap.Early.Index.DC.Exclusion.PathName.Enumeration
end
