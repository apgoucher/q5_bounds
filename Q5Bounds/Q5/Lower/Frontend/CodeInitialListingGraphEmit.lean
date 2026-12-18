import Q5Bounds.Q5.Lower.Frontend.CodeInitialListingGraphOrigin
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

open private emit congrCovered from Q5Bounds.Q5.Lower.Frontend.CodeInitialListingGraphOrigin

attribute [local irreducible] Q5Bounds.Choice.SetForcing.Atomic.translate

private theorem writeAt (tab : Table Γ w S σ Y E F) (C : Short.Rules Γ w)
    (vp : Pf Γ (Force.valid w p) 512) (low : Pf Γ (entry E u b) (2^246))
    (parent : Pf Γ (checkAt S σ) 512) (lt : Pf Γ (.mem a σ) 512) (ck : Pf Γ (checkAt i a) 512)
    (act : Pf Γ (Atoms.EqLogic.active w p b Y) (2^240)) (row : Pf Γ (assigned w σ p a u) 512)
    : Pf Γ (Link w p F i b) (2^248+2^245) := by
  let P := Atoms.EqLogic.active w p b Y
  have l := Force.addContext Γ P
  have tab' : Table (P :: Γ) w S σ Y E F := tab.map l
  have out := tab'.insert (p:=p) (a:=a) (b:=b) (u:=u) (i:=i) (C.map l)
    (Order.extra P vp) (Order.extra P low) (Order.extra P parent) (Order.extra P lt)
    (Order.extra P ck) (get List.mem_cons_self) (pad (Order.extra P row) (by decide))
  exact pad (out.inlineProof act) (by decide)

private theorem publishIndex {ρ : Fin 4 → Fin n} (C : Short.Rules Γ w)
    (vp : Pf Γ (Force.valid w p) 512) (mem : Pf Γ (memAt w p i (ρ 2)) (2^246))
    (link : Pf Γ (Link w p (ρ 1) i (ρ 0)) (2^248+2^245)) :
    Pf Γ (tr p w.carrier w.order ρ (ex indexF)) (2^248+2^245+3100) := by
  refine forceEx (d:=2^248+2^245+1600) (φ:=indexF) (σ:=ρ) (i:=i) C.O vp .arrow (by decide +kernel) ?_
  refine emit (p:=p) (ρ:=Fin.cases i ρ) C vp ?_ ?_
  · rw [show Fin.cases i ρ (0:Fin 5) = i from rfl, show Fin.cases i ρ (3:Fin 5) = ρ 2 from rfl]
    exact mem
  · rw [show Fin.cases i ρ (2:Fin 5) = ρ 1 from rfl, show Fin.cases i ρ (0:Fin 5) = i from rfl,
        show Fin.cases i ρ (1:Fin 5) = ρ 0 from rfl]
    exact link

/-- Publish the actual entry at the condition which just assigned its
ground input. Reuse the *same* checked index to prove membership in S. -/
theorem Table.emitAt (tab : Table Γ w S σ Y E F) (C : Short.Rules Γ w)
    (vp : Pf Γ (Force.valid w p) 512) (low : Pf Γ (entry E u b) (2^246))
    (parent : Pf Γ (checkAt S σ) 512) (lt : Pf Γ (.mem a σ) 512) (ck : Pf Γ (checkAt i a) 512)
    (act : Pf Γ (Atoms.EqLogic.active w p b Y) (2^240)) (row : Pf Γ (assigned w σ p a u) 512)
    (eq : Pf Γ (eqAt w p x b) (2^245)) :
    Pf Γ (covered w p F S Y x) (2^248+2^246) := by
  have link := writeAt tab C vp low parent lt ck act row
  have child := Decide.Graph.realiseAt w p C.E C.pair C.zero C.uniq parent lt ck
  have mem := Decide.childMember (x:=i) (y:=S) C.A vp child
  let τ : Fin 4 → Fin n := Fin.cases b (three F S Y)
  have h := publishIndex (p:=p) (ρ:=τ) (i:=i) C vp (pad mem (by decide)) link
  exact pad (congrCovered (F:=F) (S:=S) (Y:=Y) C.A vp eq h) (by decide)

end Q5Bounds.Frontend.SetProof.GraphCollect.Assemble.Gap.Early.Index.DC.Exclusion.PathName.Enumeration
end
