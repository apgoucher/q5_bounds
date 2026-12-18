import Q5Bounds.Q5.Lower.Frontend.CodeHeadShortCover
import Q5Bounds.Q5.Lower.Frontend.CodeSitePowerFullIndex
import Q5Bounds.Q5.Lower.Frontend.CodeSitePowerFullUnique
import Q5Bounds.Q5.Lower.Frontend.CodeHeadShortSupply

/-! The restriction at i agrees with the whole sequence at every j in i.
Choose the restricted entry densely, pass it to the whole sequence, and
use uniqueness there. No inverse to a name transport is required. -/
noncomputable section
namespace Q5Bounds.Frontend.SetProof.HeadForcing.Dependent
open Q5Bounds.Q5.Lower
open LaverWA0 VonNeumannArithmetic
open CodeInduction CodeInduction.ForcedFinish
open SetArithmetic (rename two three)
open GraphKit (depth)
open Force (Pf K Site get pad ap carry comp edge carryEdge carryValid)
open Atoms.EqLogic (eqAt memAt)
open Foundation (carryMem)
open GraphCollect.Assemble.Gap.Early.Index.DC.First
open Q5Bounds.Choice (seqFormula)
open Transition (refineHistory carryHistory)
open Transition.Short (Rules carryLink belowLink)
open Transition.Short.Origin (obtainValue)
open Search.Reflection.Operation.Forward.Joint.Lookup.Listing.Power.Recode.Common (historyUnique)
open private lower from Q5Bounds.Q5.Lower.Frontend.CodeSiteRankDown
open Source.Forcing.Realize.Critical (forceDepth)
variable {n m d e : Nat} {Γ : List (HF.Formula n)} {Δ : List (HF.Formula m)}
  {w : Site n} {f : Fin n → Fin m} {p q r s a i j b y z κ X : Fin n}
private theorem trBot {k : Nat} {σ : Fin k → Fin n} {p c d : Fin n} :
    tr p c d σ (.bot : HF.Formula k) = .bot := rfl

private theorem boundedMem : depth (memAt w p j i) ≤ 640 :=
  (Source.Forcing.Realize.Critical.forceDepth (.mem (0:Fin 2) 1) p w.carrier w.order
    (two j i)).trans (show _ ≤ 640 by decide)

attribute [local irreducible] Q5Bounds.Choice.SetForcing.Atomic.translate

private def against : HF.Formula 3 :=
  .all (.imp (andF (VonNeumannArithmetic.ordered 2 3 0) (.mem 0 1)) .bot)

private theorem changeValue (C : Rules Γ w) (vp : Pf Γ (Force.valid w p) 512)
    (l : Pf Γ (Link w p s j b) 0) (h : Pf Γ (eqAt w p b y) (2^246)) :
    Pf Γ (Link w p s j y) (2^246+5000) := by
  let d := 2^246+4
  have refl (u : Fin n) := pad (ap (C.A.here.refl p u) vp) (show _ ≤ d by unfold d; decide)
  have back := Transition.Short.Inject.flipEq C.A vp h
  have eq : EqualAt Γ w p (three s j b) (three s j y) d :=
    ⟨Fin.cases (refl s) (Fin.cases (refl j)
      (Fin.cases (pad h (by unfold d; decide)) (fun k => k.elim0))),
     Fin.cases (refl s) (Fin.cases (refl j) (Fin.cases back (fun k => k.elim0)))⟩
  have sm : depth (entry (0:Fin 3) 1 2) ≤ 140 := by decide +kernel
  exact pad (ap (eq.transfer C.A vp (by unfold d; decide) sm) l) (by unfold d; decide +kernel)

private theorem rejectEntry (O : Force.Preorder Γ w) (vq : Pf Γ (Force.valid w q) 512)
    (vr : Pf Γ (Force.valid w r) 512) (rq : Pf Γ (edge w r q) 512)
    (no : Pf Γ (tr q w.carrier w.order (three s j y) against) 0)
    (read : Pf Γ (Link w r s j y) (2^246+5000)) : Pf Γ .bot (2^246+5100) := by
  have n := descend (a:=against) O (.every .arrow) (by decide +kernel)
    vq vr (pad rq (by decide)) no
  have bad := applyAt (a:=against) (b:=.bot) (by decide +kernel) read vr (ap (O.refl r) vr) n
  rw [trBot] at bad
  exact pad bad (by decide +kernel)

/-- The two entries being compared meet at an actual refinement, with
no assumption that the delivered restricted value was the requested y. -/
private theorem rendezvous (C : Rules Γ w)
    (vp : Pf Γ (Force.valid w p) 512) (vq : Pf Γ (Force.valid w q) 512)
    (vr : Pf Γ (Force.valid w r) 512) (qp : Pf Γ (edge w q p) 512)
    (rq : Pf Γ (edge w r q) 512)
    (h : Pf Γ (Previous w p s a i) 0)
    (right : Pf Γ (History w p κ X a) 0)
    (hi : Pf Γ (memAt w p j i) 0) (read : Pf Γ (Link w p a j y) 0)
    (no : Pf Γ (tr q w.carrier w.order (three s j y) against) 0)
    (sb : Pf Γ (Link w r s j b) 0) : Pf Γ .bot (2^246+5100) := by
  have rp := chainJoin C.O vp vq vr rq qp
  have tag := lower C.A vp vr rp hi
  have later := Previous.below C.O vp vr (pad rp (by decide)) h
  have p₁ := Previous.use C.O vr later tag sb
  have p₂ := belowLink C.O vp vr (pad rp (by decide)) read
  have hist := refineHistory C.O vp vr (pad rp (by decide)) right
  have eq := historyUnique C vr (pad hist (by decide)) (pad p₁ (by decide)) (pad p₂ (by decide))
  exact rejectEntry C.O vq vr rq no (changeValue C vr sb eq)

private theorem reverseLow (C : Rules Γ w) (vp : Pf Γ (Force.valid w p) 512)
    (h : Pf Γ (Previous w p s a i) 0)
    (left : Pf Γ (History w p i X s) (2^245))
    (right : Pf Γ (History w p κ X a) 0)
    (hi : Pf Γ (memAt w p j i) 0) (read : Pf Γ (Link w p a j y) 0) :
    Pf Γ (Link w p s j y) (2^246+6000) := by
  refine pad (introAt (σ:=three s j y) (C:=w.carrier) (D:=w.order)
    (a:=against) (b:=.bot) (d:=2^246+5500) p (by decide +kernel) ?_) (by decide)
  intro m Δ f k q vq qp no
  rw [trBot]
  rw [SetArithmetic.three_map] at no
  have tag := lower (C.A.map k) (carryValid k vp) (pad vq (by decide))
    qp (carryMem k hi)
  have lhs := refineHistory (C.O.map k) (carryValid k vp) (pad vq (by decide))
    (pad qp (by decide)) (carryHistory k left)
  refine pad (obtainValue (e:=2^246+5200) (C.map k) (pad vq (by decide))
    (pad tag (by decide)) lhs ?_) (by decide)
  intro l Ξ g z r b vr rq _ sb
  let P := edge (w.map (g ∘ f)) r (g q)
  have x := Force.addContext Ξ P
  have all := comp k (comp z x)
  have no' := carryAt z no
  rw [SetArithmetic.three_map] at no'
  have out := rendezvous (C.map all) (carryValid all vp)
    (pad (carry (comp z x) vq) (by decide)) (Order.extra P vr)
    (pad (carry (comp z x) qp) (by decide)) (get List.mem_cons_self)
    (Previous.map all h) (carryHistory all right) (carryMem all hi)
    (carryLink all read) (Order.extra P no') (Order.extra P sb)
  exact pad (Order.Compose.Joint.GuardRow.cutHere rq (of_decide_eq_true rfl)
    (of_decide_eq_true rfl) out) (by decide)

private theorem bindThree {A B D Z : HF.Formula n}
    (h : Pf Γ A (2^245)) (r : Pf Γ B (2^245)) (m : Pf Γ D (2^245))
    (out : Pf (D :: B :: A :: Γ) Z (2^246+6000))
    (a : depth A ≤ 640) (b : depth B ≤ 640)
    (c : depth D ≤ 640) (t : depth Z ≤ 640) :
    Pf Γ Z (2^246+2^242) := by
  apply (h.cut ((Order.extra A r).cut ((Order.extra B (Order.extra A m)).cut out))).enlarge _ (by decide)
  simp only [price,depth,K]
  omega

private theorem boundedPrevious : depth (Previous w p s a i) ≤ 640 :=
  (forceDepth previousIndex p w.carrier w.order (three s a i)).trans (by decide +kernel)

private theorem boundedHistory : depth (History w p κ X a) ≤ 640 :=
  (forceDepth (seqFormula (0:Fin 3) 1 2)
    p w.carrier w.order (three a κ X)).trans (by decide +kernel)

private theorem boundedLink : depth (Link w p s j y) ≤ 640 :=
  (forceDepth (entry (0:Fin 3) 1 2) p w.carrier w.order (three s j y)).trans
    (by decide +kernel)

theorem Previous.reverse (C : Rules Γ w) (vp : Pf Γ (Force.valid w p) 512)
    (h : Pf Γ (Previous w p s a i) (2^245))
    (left : Pf Γ (History w p i X s) (2^245))
    (right : Pf Γ (History w p κ X a) (2^245))
    (m : Pf Γ (memAt w p j i) (2^245)) (read : Pf Γ (Link w p a j y) 0) :
    Pf Γ (Link w p s j y) (2^246+2^242) := by
  let A := Previous w p s a i
  let B := History w p κ X a
  let D := memAt w p j i
  have k : Force.extend id Γ (D :: B :: A :: Γ) := Atoms.EqLogic.keep fun _ b =>
    .tail _ (.tail _ (.tail _ b))
  have out : Pf (D :: B :: A :: Γ) (Link w p s j y) (2^246+6000) :=
    reverseLow (w:=w) (p:=p) (y:=y) (X:=X) (C.map k) (carryValid k vp)
      (s:=s) (a:=a) (i:=i) (κ:=κ) (j:=j)
      (get (.tail _ (.tail _ List.mem_cons_self))) (carryHistory k left)
      (get (.tail _ List.mem_cons_self)) (get List.mem_cons_self) (carryLink k read)
  exact bindThree h right m out boundedPrevious boundedHistory boundedMem boundedLink

end Q5Bounds.Frontend.SetProof.HeadForcing.Dependent
end
