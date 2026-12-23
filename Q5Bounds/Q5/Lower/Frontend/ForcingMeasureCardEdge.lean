import Q5Bounds.Q5.Lower.Frontend.CodeCheckRealise
import Q5Bounds.Q5.Lower.Frontend.CodeDecideMember
import Q5Bounds.Q5.Lower.Frontend.ForcingJointSetup
import Q5Bounds.Q5.Lower.Frontend.ForcingMeasurePinHead

/-! # Forced membership of the two checked stage indices

The check of the larger index lists the smaller check with an empty
tag. At any valid condition the forced equality of the parent with
itself turns this active row into the fourth measure test.
-/
noncomputable section
namespace Q5Bounds.Frontend.SetProof.Measure.Seed.Support
open Q5Bounds.Q5.Lower
open LaverWA0 VonNeumannArithmetic
open GraphKit (depth depth_rename)
open Force (Pf T K Site valid tr checkAt pad get)
open Atoms.EqLogic (memAt)

variable {n d e h : Nat} {Γ : List (HF.Formula n)} {w : Site n}
  {p a b x y : Fin n}

/-- Check membership needs only the two check equations and their ground
edge. Discharging the four local hypotheses by implication keeps the
heights of the incoming proofs under a maximum. -/
theorem checkMember (A : Foundation.Data Γ w) (E : Order.EqEnv Γ)
    (pair : Order.pairLaw n ∈ Γ) (zero : Pf Γ (ex (empty 0)) 512)
    (uq : Decide.CheckUnique.Small Γ) (v : Pf Γ (valid w p) T)
    (m : Pf Γ (.mem a b) d) (left : Pf Γ (checkAt x a) e) (right : Pf Γ (checkAt y b) h) :
    Pf Γ (memAt w p x y) (max (T+1313) (max d (max e h))+12) := by
  let Δ := checkAt y b :: checkAt x a :: HF.Formula.mem a b :: valid w p :: Γ
  have i : Force.extend id Γ Δ :=
    Atoms.EqLogic.keep fun _ u => .tail _ (.tail _ (.tail _ (.tail _ u)))
  have z : Pf Δ (ex (empty 0)) 512 :=
    zero.weaken fun _ u => .tail _ (.tail _ (.tail _ (.tail _ u)))
  have active : Pf Δ (Decide.child w p x y) (T+1289) :=
    Decide.Graph.realiseAt (a:=b) (b:=a) w p (E.map i)
      (.tail _ (.tail _ (.tail _ (.tail _ pair)))) z (uq.map i)
      (get List.mem_cons_self) (get (.tail _ (.tail _ List.mem_cons_self)))
      (get (.tail _ List.mem_cons_self))
  have live : Pf Δ (valid w p) 512 :=
    get (.tail _ (.tail _ (.tail _ List.mem_cons_self)))
  have yes : Pf Δ (memAt w p x y) (T+1313) :=
    Decide.childMember (w:=w) (A.map i) live active
  apply ((((yes.impI.impI.impI.impI.mp v).mp m).mp left).mp right).enlarge
  · have u := Decide.checkDepth x a
    have t := Decide.checkDepth y b
    have s : depth (memAt w p x y) ≤ 86 := Atoms.Mem.memDepth ..
    simp only [price, valid, depth, K]
    omega
  · omega

theorem cardEdge (ρ : Fin 7 → Fin n) (A : Foundation.Data Γ w) (E : Order.EqEnv Γ)
    (pair : Order.pairLaw n ∈ Γ) (zero : Pf Γ (ex (empty 0)) 512)
    (uq : Decide.CheckUnique.Small Γ) (v : Pf Γ (valid w p) T)
    (m : Pf Γ (.mem a b) d) (k : Pf Γ (checkAt (ρ 1) a) e)
    (l : Pf Γ (checkAt (ρ 2) b) h) :
    Pf Γ (tr w p ρ (.mem 1 2)) (max (T+1313) (max d (max e h))+12) :=
  checkMember A E pair zero uq v m k l

open Prepared.Bearing
open SetArithmetic (rename)
open Pinned (targetSite)
open private Order.Given Order.Given.mk Order.Given.split Order.Given.pf
  Order.Given.left Order.Given.right from Q5Bounds.Q5.Lower.Frontend.CodeOrderRegular
open private anchorDepth from Q5Bounds.Q5.Lower.Frontend.ForcingBearing
open private Pin.reg from Q5Bounds.Q5.Lower.Frontend.ForcingBearingStep

private theorem firstEdge {j : Fin 8 → Fin n} (g : Pf Γ (rename j anchor) 0) :
    Pf Γ (.mem (j 1) (j 3)) 566 := by
  have t := Order.Given.mk g ((depth_rename j anchor).le.trans (anchorDepth.trans (by decide)))
  have u := Order.Given.left (Order.Given.split t)
  have stages := Order.Given.left (Order.Given.split u)
  have afterOne := Order.Given.right (Order.Given.split stages)
  have afterTwo := Order.Given.right (Order.Given.split afterOne)
  have third := Pin.reg (Order.Given.left (Order.Given.split afterTwo)) (by decide)
  have chain := Order.Given.left (Order.Given.split (Order.Given.right (Order.Given.split u)))
  have k : Pf Γ (.mem (j 1) (j 2)) 512 :=
    Force.pad (Order.Given.pf (Order.Given.left (Order.Given.split chain))) (by decide)
  have l : Pf Γ (.mem (j 2) (j 3)) 512 :=
    Force.pad (Order.Given.pf (Order.Given.left
      (Order.Given.split (Order.Given.right (Order.Given.split chain))))) (by decide)
  exact Order.Compose.trans (HeadSite.PinBuild.ordinal third) l k

/-- The anchor gives the two adjacent memberships through the intermediate
head. Transitivity of stage three puts stage one in stage three. -/
theorem groundCardEdge (Ω : List (HF.Formula 1)) :
    Pf (HeadSite.expanded Ω) (.mem 6 8) 950 := by
  let P := rename HeadSite.graphSlots anchor
  have g : Pf (HeadSite.expanded Ω) P 384 := HeadSite.asAnchor (HeadSite.full Ω)
  have edge := firstEdge (j:=HeadSite.graphSlots)
    (get (Γ:=P :: HeadSite.expanded Ω) (u:=P) (d:=0) List.mem_cons_self)
  exact edge.inlineProof g

variable {Ω : List (HF.Formula 1)} {α : Fin 19 → Fin n}

/-- The equality, pairing, empty-set and check uniqueness laws are all
closed inputs of the original setup. No assumption on the relationship
of p to the two pins is required. -/
theorem cardEdgeAtHead (ρ : Fin 7 → Fin n)
    (i : Force.extend α (HeadSite.expanded (setupTheory Ω)) Γ)
    (col : Atoms.Equation.Instances Ω)
    (v : Pf Γ (valid (targetSite α) p) T)
    (k : Pf Γ (checkAt (ρ 1) (α 6)) e) (l : Pf Γ (checkAt (ρ 2) (α 8)) h) :
    Pf Γ (tr (targetSite α) p ρ (.mem 1 2)) (max (T+1313) (max e h)+12) := by
  have c := (Order.Compose.Joint.Ordinals.headClosed (setupTheory Ω)).map i
  have eqs := (orderInputs Ω).equality
  have E : Order.EqEnv Γ := ⟨c _ eqs.refl,c _ eqs.symm,c _ eqs.trans,c _ eqs.mem⟩
  have pair : Order.pairLaw n ∈ Γ := c _ (inputPairing _)
  have seed : closedAtInput NumberSetup.seed ∈ setupTheory Ω :=
    inductionKept (.tail _ (numberSeed _))
  have zero : Pf Γ (ex (empty 0)) 512 := Decide.NumberCases.obtainZero (get (c _ seed))
  have ax : closedAtInput Decide.CheckUnique.ax ∈ setupTheory Ω :=
    inductionKept (.tail _ (numbersKept List.mem_cons_self))
  have uq : Decide.CheckUnique.Small Γ :=
    Decide.CheckUnique.derive E (c _ (setupExt Ω)) (c _ ax)
  have m : Pf Γ (.mem (α 6) (α 8)) 950 := Force.carry i (groundCardEdge _)
  exact Force.pad (cardEdge ρ (Pinned.siteAt i (setupSite col)) E pair zero uq v m k l)
    (by unfold T; omega)

end Q5Bounds.Frontend.SetProof.Measure.Seed.Support
end
