import Q5Bounds.Q5.Lower.Frontend.CodeInitialHistoryMixArea
import Q5Bounds.Q5.Lower.Frontend.CodeInitialHistoryMixLift
import Q5Bounds.Q5.Lower.Frontend.CodeInitialHistoryContainsEdge
import Q5Bounds.Q5.Lower.Frontend.CodeInitialHistoryProject

/-! # Lift an arbitrary strengthening of the lower projection -/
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
open Search.Reflection.Operation.Forward.Joint
open Search.Reflection.Operation.Forward.Joint.Lookup.Listing
open Transversal (assigned assignedMap assignedSize)
open Decide (carryCheck)
open Decide.Graph (carryPair)
open Atoms.EqLogic (active memAt eqAt)
open GroundRules (Ready Rule)
variable {n m d e : Nat} {Γ : List (HF.Formula n)} {Δ : List (HF.Formula m)}
  {w : Site n} {f : Fin n → Fin m}
  {S Y F E σ p q r z c a i b u x y j H t v : Fin n}
local notation "op" => VonNeumannArithmetic.ordered

open GraphKit.Orders (cutF)
open Measure.Pinned (joint together)
open Atoms.Equation (openOne)
variable {α : Fin 7 → Fin n}
  {η C B T C' B' r' x' h : Fin n}

private theorem useJoint (k : Pf Γ (joint w z h) (2^246))
    (go : ∀ {m} {Δ : List (HF.Formula m)} {f : Fin n → Fin m}, Force.extend f Γ Δ →
      ∀ r, Pf Δ (Force.valid (w.map f) r) 512 →
      Pf Δ (edge (w.map f) r (f z)) (2^245) →
      Pf Δ (edge (w.map f) r (f h)) (2^245) → Pf Δ .bot d) :
    Pf Γ .bot (max d (2^246)+256) := by
  refine pad (openOne (q:=.bot) (e:=d) k (of_decide_eq_true rfl) (of_decide_eq_true rfl) ?_) (by omega)
  intro Ξ j row
  have t : Hit Ξ (together (w.map Fin.succ) 0 z.succ h.succ) 0 :=
    ⟨row,of_decide_eq_true rfl⟩
  exact go j 0 (pad t.left.pf (by decide)) (pad t.right.left.pf (by decide))
    (pad t.right.right.pf (by decide))

theorem Scope.lift (s : Scope Γ α p t η r x C B T C' B' r' x' q)
    (vz : Pf Γ (.mem z C') 512) (_va : Pf Γ (.mem a C) 512)
    (cut : Pf Γ (cutF z (α 5) a) 512) (_vh : Pf Γ (.mem h C) 512)
    (ha : Pf Γ (entry B h a) (2^245))
    (go : ∀ {m} {Δ : List (HF.Formula m)} {f : Fin n → Fin m}, Force.extend f Γ Δ →
      ∀ r, Pf Δ (.mem r (f C')) 512 → Pf Δ (entry (f B') r (f z)) (2^245) →
      Pf Δ (entry (f B') r (f h)) (2^245) → Pf Δ .bot d) :
    Pf Γ .bot (max d (2^247)+2^243) := by
  refine pad (s.withArea (d:=max d (2^246)+256) ?_) (by omega)
  intro m Δ f k H M Z
  have c := carry k cut
  rw [Order.Compose.renCut] at c
  have g := Z.jointAt (w₀:=⟨f C,f B,f q⟩) (r:=f z) (a:=f h) (s.low.map k) (carry k vz) c
    (carry k ha)
  exact useJoint (d:=d) g fun l => go (comp k l)

theorem Scope.ramps (s : Scope Γ α p t η r x C B T C' B' r' x' q) :
    Ramps Γ ⟨C,B,q⟩ ⟨C',B',q⟩ (α 5) where
  early := fun j _ v => pad ((s.map j).validLater v) (by decide)
  both := fun j _ _ l h k => (s.map j).edgeLater l h k
  down := fun i r p d vz vy e go => (s.map i).project (z:=r) (y:=p) (d:=d) vz vy e go
  rise := fun i z a h d vz va cut vh ha go =>
    (s.map i).lift (z:=z) (a:=a) (h:=h) (d:=d) vz va cut vh ha go

end Q5Bounds.Frontend.SetProof.GraphCollect.Assemble.Gap.Early.Index.DC.Exclusion.PathName.Enumeration
end
