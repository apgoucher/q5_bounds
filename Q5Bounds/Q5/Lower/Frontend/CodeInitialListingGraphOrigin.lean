import Q5Bounds.Q5.Lower.Frontend.CodeInitialListingGraphRows

/-! # Every registered old child gets an index at a refinement -/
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

open GraphKit.Orders (inLevelF coordinateF)

/-- A child of Y was obtained from a low ground name, say u. The choice
of u may depend on the condition which activates that child. -/
def Origin (Γ : List (HF.Formula n)) (w : Site n) (Y E σ : Fin n) : Prop :=
  ∀ {m} {Δ : List (HF.Formula m)} {f : Fin n → Fin m}, Force.extend f Γ Δ →
    ∀ p b, Pf Δ (Force.valid (w.map f) p) 512 →
    Pf Δ (Atoms.EqLogic.active (w.map f) p b (f Y)) 512 →
    ∀ {d : Nat}, (∀ {l} {Ξ : List (HF.Formula l)} {g : Fin m → Fin l}, Force.extend g Δ Ξ →
      ∀ u, Pf Ξ (entry (g (f E)) u (g b)) (2^246) →
      Pf Ξ (inLevelF u (g (f σ))) (2^200) → Pf Ξ .bot d) →
    Pf Δ .bot (max d (2^246)+2^244)

def indexF : HF.Formula 5 := andF (.mem 0 3) (entry 2 0 1)
def covered (w : Site n) (p F S Y x : Fin n) :=
  tr p w.carrier w.order (Fin.cases x (three F S Y)) (ex indexF)

private theorem pushMem {ρ : Fin 5 → Fin n} (h : Pf Γ (memAt w p (ρ 0) (ρ 3)) d) :
    Pf Γ (tr p w.carrier w.order ρ (.mem 0 3)) d := h

attribute [local irreducible] Q5Bounds.Choice.SetForcing.Atomic.translate

private theorem emit {ρ : Fin 5 → Fin n} (C : Short.Rules Γ w)
    (vp : Pf Γ (Force.valid w p) 512) (m : Pf Γ (memAt w p (ρ 0) (ρ 3)) (2^246))
    (row : Pf Γ (Link w p (ρ 2) (ρ 0) (ρ 1)) (2^248+2^245)) :
    Pf Γ (tr p w.carrier w.order ρ indexF) (2^248+2^245+1600) := by
  refine forceBoth (P:=.mem 0 3) (S:=entry 2 0 1) (σ:=ρ) (d:=2^246) (e:=2^248+2^245)
    C.A C.O vp (.inr ⟨0,3,rfl⟩) .arrow (by decide +kernel) (pushMem (ρ:=ρ) m) ?_
  rw [show entry (2:Fin 5) 0 1 = rename (three 2 0 1) (entry 0 1 2) by rfl,
    reindex,SetArithmetic.three_map]
  exact row

private theorem congrCovered (A : Foundation.Data Γ w) (vp : Pf Γ (Force.valid w p) 512)
    (eq : Pf Γ (eqAt w p x b) (2^245)) (ans : Pf Γ (covered w p F S Y b) d) :
    Pf Γ (covered w p F S Y x) (max d (2^247)+1) := by
  have self (a : Fin n) : Pf Γ (eqAt w p a a) (2^246) :=
    pad (ap (A.here.refl p a) vp) (by decide)
  have same : EqualAt Γ w p (Fin.cases b (three F S Y)) (Fin.cases x (three F S Y)) (2^246) :=
    ⟨Fin.cases (pad (Short.Inject.flipEq A vp eq) (by decide)) (fun j => self (three F S Y j)),
     Fin.cases (pad eq (by decide)) (fun j => self (three F S Y j))⟩
  have law := same.transfer (a:=ex indexF) A vp (by decide) (by decide +kernel)
  have pull := pad law (by decide +kernel : _ ≤ 2^247)
  exact pad (ap pull ans) (by omega)

end Q5Bounds.Frontend.SetProof.GraphCollect.Assemble.Gap.Early.Index.DC.Exclusion.PathName.Enumeration
end
