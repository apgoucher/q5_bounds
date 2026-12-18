import Q5Bounds.Q5.Lower.Frontend.CodeSiteMeasureGraphBoundsBase
import Q5Bounds.Q5.Lower.Frontend.CodeSiteRankPowerEntry

/-! # Opening and assembling a forced graph entry

A forced graph entry has a pair witness at a refinement. Open the
membership once more to recover an active tag of the graph. In the
reverse direction, an active tag and a forced pair suffice immediately. -/
noncomputable section
namespace Q5Bounds.Frontend.SetProof.Search.Reflection.Operation.Forward.Joint.Lookup.Listing.SeedTests
open Q5Bounds.Q5.Lower
open LaverWA0 VonNeumannArithmetic
open CodeInduction
open SetArithmetic (rename two three)
open GraphKit (depth)
open Force (Pf T K tr named get pad comp carry edge)
open Atoms.EqLogic (memAt eqAt)
open Measure.Pinned (targetSite validAt)
open Prepared.Bearing.HeadSite (expanded)
open private Listing.basis Listing.lower from Q5Bounds.Q5.Lower.Frontend.CodeSiteRankDown
open private Listing.atomicAt from Q5Bounds.Q5.Lower.Frontend.CodeSiteRankTrans
open private Force.trRename from Q5Bounds.Q5.Lower.Frontend.CodeSetForceProof

variable {n m d : Nat} {Γ : List (HF.Formula n)} {Δ : List (HF.Formula m)}
  {f : Fin n → Fin m} {Ω : List (HF.Formula 1)} {α : Fin 19 → Fin n}
  {S U G W M L H B p q x y z : Fin n} {t : Fin 6 → Fin n}

attribute [local irreducible] Force.tr Force.checkAt memAt eqAt

open Force (carryValid carryEdge carryTr)
open private Union.botAt from Q5Bounds.Q5.Lower.Frontend.CodeSiteRankUnionIntro
variable {w : Force.Site n}
local notation "op" => VonNeumannArithmetic.ordered

private def witnessF : HF.Formula 4 := andF (op 2 3 0) (.mem 0 1)

theorem orderedAtSlots {l : Nat} (w : Force.Site n) (p : Fin n) (σ : Fin l → Fin n) (i j k : Fin l) :
    tr w p σ (op i j k) = tr w p (three (σ i) (σ j) (σ k)) (op 0 1 2) := by
  change tr w p σ (rename (three i j k) (op 0 1 2)) = _
  rw [Force.trRename,SetArithmetic.three_map]

theorem entryOfActive (A : Foundation.Data Γ w) (vp : Pf Γ (Force.valid w p) 512)
    (nz : Pf Γ (named w z) T) (act : Pf Γ (Atoms.EqLogic.active w p z G) (8*T))
    (o : Pf Γ (tr w p (three x y z) (op 0 1 2)) (15*T)) :
    Pf Γ (tr w p (three G x y) (entry 0 1 2)) (30*T) := by
  have mem := Decide.childMember A vp act
  unfold entry ex
  refine pad (Decide.belowI (d:=25*T) (by decide) ?_) (by decide)
  intro m Δ f i q vq qp no
  rw [Union.botAt]
  rw [SetArithmetic.three_map] at no
  have D := A.map i
  have op' := carryTr i o
  rw [SetArithmetic.three_map] at op'
  have oa := Collection.advance D (carryValid i vp) vq qp op' (by decide)
  have ma := Listing.lower D (carryValid i vp) vq qp (Foundation.carryMem i mem)
  have both : Pf Δ (tr (w.map f) q (Fin.cases (f z) (three (f G) (f x) (f y)))
      witnessF) (max (18*T) T + 9100) := by
    unfold witnessF
    refine Decide.both (d:=18*T) D.order vq (by decide) (by decide) ?_ ?_
    · rw [orderedAtSlots]
      exact pad oa (by decide)
    · rw [Listing.atomicAt]
      exact pad ma (by decide)
  have reject := Force.allE (u:=Force.N witnessF) (by decide) no (carry i nz)
  have qq := Force.self D.order (pad vq (by decide))
  have bad := Force.mp (e:=20*T) (a:=witnessF) (b:=.bot) (by decide) reject
    (pad vq (by decide)) (pad qq (by decide)) (pad both (by decide))
  rw [Union.botAt] at bad
  exact pad bad (by decide)

theorem openActiveEntry (A : Foundation.Data Γ w) (vp : Pf Γ (Force.valid w p) 512)
    (h : Pf Γ (tr w p (three G x y) (entry 0 1 2)) (60*T))
    (go : ∀ {m} {Δ : List (HF.Formula m)} {f : Fin n → Fin m}, Force.extend f Γ Δ →
      ∀ r t z, Pf Δ (Force.valid (w.map f) r) 512 →
        Pf Δ (edge (w.map f) r (f p)) (2*T) → Pf Δ (named (w.map f) t) 512 →
        Pf Δ (tr (w.map f) r (three (f x) (f y) t) (op 0 1 2)) (15*T) →
        Pf Δ (Atoms.EqLogic.active (w.map f) r z (f G)) 512 →
        Pf Δ (eqAt (w.map f) r t z) 512 → Pf Δ .bot d) :
    Pf Γ .bot (max d (90*T) + 1000) := by
  have pp := Force.self A.order (pad vp (by decide))
  rw [← Union.botAt w p (three G x y)]
  refine pad (Force.mp (a:=.all (Force.N witnessF)) (b:=.bot) (e:=max d (90*T)+300)
    (by decide) h (pad vp (by unfold T; omega)) (pad pp (by unfold T; omega)) ?_) (by omega)
  refine pad (Decide.forallI (d:=max d (90*T)+280) (by decide) ?_) (by omega)
  intro m Δ f i t nt
  refine pad (Decide.belowI (d:=max d (90*T)+260) (by decide) ?_) (by omega)
  intro k Ξ g j q vq qp pair
  rw [Union.botAt]
  have ij := comp i j
  have D := A.map ij
  unfold witnessF at pair
  have ord := Decide.firstAt D.order vq (by decide) (by decide) pair
  have mem := Decide.secondAt D.order vq (by decide) (by decide) pair
  rw [orderedAtSlots] at ord
  rw [Listing.atomicAt] at mem
  have qq := Force.self D.order (pad vq (by decide))
  refine pad (Foundation.witness (k:=d) mem (pad vq (by decide)) qq ?_) (by unfold T; omega)
  intro l Θ u o r z vr rq act tz
  have io := comp ij o
  have C := A.map io
  have v := carryValid o vq
  have qp' := carryEdge o qp
  have low := Force.join C.order (pad (carryValid io vp) (by decide)) (pad v (by decide))
    (pad vr (by decide)) (pad rq (by decide)) (pad qp' (by decide))
  have old := carryTr o ord
  rw [SetArithmetic.three_map] at old
  have now := Collection.advance C v vr rq old (by decide)
  exact go io r (u (g t)) z vr (pad low (by decide)) (carry (comp j o) nt)
    (pad now (by decide)) act tz

open Atoms.EqLogic (activeDepth)
open Order.Compose (Hit Goal done)
open private Decide.Graph.activatePair from Q5Bounds.Q5.Lower.Frontend.CodeCheckRealiseTag
open private Line.rename_and from Q5Bounds.Q5.Lower.Frontend.CodeLineTheory

variable {u J r c : Fin n}

/-! ## Empty tags at the last power name -/

private theorem opening {P : HF.Formula (n+1)} (_ : Hit Γ (ex P) d) :
    Force.extend Fin.succ Γ (P :: Γ.map (rename Fin.succ)) := Order.added P Γ

private theorem moveEmpty (E : Order.EqEnv Γ) (o : Pf Γ (VonNeumannArithmetic.ordered x c r) 24)
    (t : Hit Γ (Decide.Graph.tag y r) 24) : Pf Γ (Decide.Graph.tag x r) 1700 := by
  have i := opening t
  have v := carry i o
  rw [Decide.Graph.orderedEq] at v
  have eq := (Union.Read.matchRow (E.map i) t.opened.right.pf v).1
  have old := carry i t.pf
  rw [Decide.Graph.tagMap] at old
  have out := Decide.Graph.moveTag (E.map i) eq old
  exact pad (t.elim (p:=Decide.Graph.tag x r) (e:=1624) (done out)
    (of_decide_eq_true rfl)) (by decide)

private theorem literalChild (filter : Power.Filtered Γ w u J U) (E : Order.EqEnv Γ)
    (o : Pf Γ (VonNeumannArithmetic.ordered x c r) 24) (l : Pf Γ (.mem r U) 24) :
    Pf Γ (Child U x) 1900 := by
  have sel := filter.selected l
  unfold Power.test at sel
  have i := opening sel
  have v := carry i o
  rw [Decide.Graph.orderedEq] at v
  have moved := moveEmpty (E.map i) v sel.opened.left
  have tag := sel.elim (p:=Decide.Graph.tag x r) (e:=1700) (done moved)
    (of_decide_eq_true rfl)
  have result : Goal Γ (Child U x) 1900 := by
    unfold Child
    refine Goal.witness (d:=1888) r ?_
    rw [Line.rename_and,Decide.Graph.tagMap]
    exact ((done l).leftRight (done tag)).raise (by decide)
  exact result (of_decide_eq_true rfl)

theorem childOfActive (filter : Power.Filtered Γ w u J U) (E : Order.EqEnv Γ)
    (act : Pf Γ (Atoms.EqLogic.active w p x U) 512) : Pf Γ (Child U x) 2048 := by
  have obs := Hit.mk act ((activeDepth ..).trans (by decide))
  have row := obs.opened.left
  have i := comp (opening obs) (opening row)
  have v := literalChild (filter.map i) (E.map i) row.opened.left.pf row.opened.right.pf
  have l := row.elim (p:=Child U.succ x.succ) (e:=1900) (done v) (of_decide_eq_true rfl)
  exact pad (obs.elim (p:=Child U x) (e:=1948) (done l) (of_decide_eq_true rfl)) (by decide)

theorem activeOfChild (h : Pf Γ (Child U x) 512) (w : Force.Site n) (p : Fin n) :
    Pf Γ (Atoms.EqLogic.active w p x U) 682 := by
  refine Bounds.openChild (d:=512) h ((activeDepth ..).trans (by decide)) ?_
  intro m Δ f _ r c l z o
  exact pad (Decide.Graph.activatePair (w.map f) (f p) z o l) (by decide)

end Q5Bounds.Frontend.SetProof.Search.Reflection.Operation.Forward.Joint.Lookup.Listing.SeedTests
end
