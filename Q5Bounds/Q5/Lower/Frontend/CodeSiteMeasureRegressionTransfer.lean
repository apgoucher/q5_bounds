import Q5Bounds.Q5.Lower.Frontend.CodeSiteMeasureRegressionRepresentative
import Q5Bounds.Q5.Lower.Frontend.CodeSiteMeasureRegression
import Q5Bounds.Q5.Lower.Frontend.CodeSiteMeasureRegressionBounds
import Q5Bounds.Q5.Lower.Frontend.CodeSiteMeasureGraphRegressive

/-! # Regressive functions on the two selected images

Choose the two representatives successively. Their image links are
literal, so the transfer of the regressive law applies after changing
both arguments by their forced equalities. The two trace entries use
the original names and persist to the common refinement.
-/
set_option pp.maxSteps 1300
noncomputable section
namespace Q5Bounds.Frontend.SetProof.Search.Reflection.Operation.Forward.Joint.Lookup.Listing.SeedTests
open Q5Bounds.Q5.Lower
open LaverWA0 VonNeumannArithmetic
open CodeInduction
open SetArithmetic (rename two three)
open Measure.Pinned (targetSite)
open Force (Pf T Site tr named edge pad carry comp carryValid carryEdge carryTr)
open Atoms.EqLogic (memAt eqAt carryEq carryActive)
open private Listing.basis from Q5Bounds.Q5.Lower.Frontend.CodeSiteRankDown

variable {n m d : Nat} {Γ : List (HF.Formula n)} {Δ : List (HF.Formula m)}
  {f : Fin n → Fin m} {ps : List (HF.Formula 5)} {α : Fin 19 → Fin n}
  {S W M L H p q r s a g x y b u j J : Fin n} {t : Fin 6 → Fin n} {ρ : Fin 7 → Fin n}
attribute [local irreducible] Force.tr memAt eqAt

open Measure.Seed (regressiveAt)
open Collection.Cross (Run ReadyRooms)
open private Force.trRename from Q5Bounds.Q5.Lower.Frontend.CodeSetForceProof
open private Listing.atomicAt from Q5Bounds.Q5.Lower.Frontend.CodeSiteRankTrans
variable {b' : Fin n}

namespace Regression

private theorem atTwo (w : Site n) (p x y z : Fin n) :
    tr w p (three x y z) (regressiveAt 0 1) = tr w p (two x y) (regressiveAt 0 1) := by
  change tr w p (three x y z) (rename (two 0 1) (regressiveAt 0 1)) = _
  rw [Force.trRename,SetArithmetic.two_map]
  rfl

private theorem bothRows (c : TraceFrame ps Γ α W M L H t ρ j S u)
    (run : Run) (rooms : ReadyRooms (Funded.inputs ps)) (paid : Collection.Payment (Funded.inputs ps))
    (vq : Pf Γ (Force.valid (targetSite α) q) 512)
    (qp : Pf Γ (edge (targetSite α) q (α 13)) 512)
    (na : Pf Γ (named (targetSite α) a) 512) (ng : Pf Γ (named (targetSite α) g) 512)
    (reg : Pf Γ (tr (targetSite α) q (two a g) (regressiveAt 0 1)) (3*T))
    (vr : Pf Γ (Force.valid (targetSite α) r) 512)
    (vs : Pf Γ (Force.valid (targetSite α) s) 512)
    (sr : Pf Γ (edge (targetSite α) s r) 512)
    (sq : Pf Γ (edge (targetSite α) s q) (T+5))
    (left : Representative Γ α S (ρ 5) r a x b)
    (right : Representative Γ α S (ρ 5) s g y b') :
    RegressionImages Γ (targetSite α) s (ρ 5) a g b b' := by
  have A := Listing.basis c.frame.head.origin
  have v := pad vs (show 512 ≤ T by decide)
  have z := pad vq (show 512 ≤ T by decide)
  have sp := Foundation.chain A c.frame.ready.live z v sq qp
  have row := Collection.advance A vr vs sr left.row (by decide +kernel)
  have ax := Foundation.descendEq A vr vs sr left.same
  have slots := Collection.relate A vs (pad na (by decide)) (pad ng (by decide))
    (pad na (by decide)) left.live right.live (pad ax (by decide)) (pad right.same (by decide))
  have law := Force.down A.order (by decide +kernel) z v sq reg
  rw [← atTwo _ _ _ _ a] at law
  have moved := Collection.changeSlots (P:=regressiveAt 0 1) A vs slots (by decide +kernel) law
  rw [atTwo] at moved
  have sent := regressiveAtTransfer run rooms paid c.frame.head.origin c.dom v
    (pad sp (by decide)) left.old right.old left.link right.link (pad moved (by decide +kernel))
  exact ⟨left.image,right.image,pad row (by decide),pad right.row (by decide),pad sent (by decide)⟩

private theorem nextMember {w : Site n} (A : Foundation.Data Γ w)
    (vq : Pf Γ (Force.valid w q) 512) (vr : Pf Γ (Force.valid w r) 512)
    (rq : Pf Γ (edge w r q) 512) (mem : Pf Γ (memAt w q g x) (55*T)) :
    Pf Γ (memAt w r g x) (60*T) := by
  have h : Pf Γ (tr w q (two g x) (.mem 0 1)) (55*T) := by
    rw [Listing.atomicAt]
    exact mem
  have k := Force.down A.order (by decide) (pad vq (by decide))
    (pad vr (by decide)) (pad rq (by decide)) h
  rw [Listing.atomicAt] at k
  exact pad k (by decide)

end Regression

theorem TraceFrame.denseRegression (c : TraceFrame ps Γ α W M L H t ρ j S u)
    (run : Run) (rooms : ReadyRooms (Funded.inputs ps)) (paid : Collection.Payment (Funded.inputs ps)) :
    DenseRegression Γ (targetSite α) (α 13) ρ := by
  intro m Δ f i q a g vq qp na ng sub fn reg go
  let h := c.map i
  have ma := h.frame.subsetFifth vq qp na sub
  have mg := h.frame.mapFifth vq qp na ng sub fn
  refine pad (h.withRepresentative (d:=320*T+7000) vq (pad qp (by decide)) na
    (pad ma (by decide)) ?_) (by decide)
  intro l Ξ k e r x b vr rq left
  let h' := h.map e
  have A := Listing.basis h'.frame.head.origin
  have rp := Collection.nextEdge A (carryValid e vq) vr h'.frame.ready.live rq (carryEdge e qp)
  have mg' := Regression.nextMember A (carryValid e vq) vr rq (Foundation.carryMem e mg)
  refine pad (h'.withRepresentative (d:=320*T+6000) vr (pad rp (by decide)) (carry e ng)
    mg' ?_) (by decide)
  intro n' Ψ z u' s y b' vs sr right
  let eu := comp e u'
  let now := h.map eu
  have D := Listing.basis now.frame.head.origin
  have sq := Collection.nextEdge D (carryValid u' vr) vs (pad (carryValid eu vq) (by decide))
    sr (carryEdge u' rq)
  have reg' := carryTr eu reg
  rw [SetArithmetic.two_map] at reg'
  have rows := Regression.bothRows now run rooms paid (carryValid eu vq) (carryEdge eu qp)
    (carry eu na) (carry eu ng) reg' (carryValid u' vr) vs sr sq (left.map u') right
  let P := edge (targetSite (z ∘ k ∘ f ∘ α)) s (z (k q))
  have ex := Force.addContext Ψ P
  have out := go (comp eu ex) s (z b) b' (pad (Order.extra P vs) (by decide))
    (Force.get List.mem_cons_self) ⟨Order.extra P rows.liveA, Order.extra P rows.liveG,
      Order.extra P rows.left, Order.extra P rows.right, Order.extra P rows.law⟩
  apply (sq.cut out).enlarge _ (by decide)
  exact of_decide_eq_true rfl

end Q5Bounds.Frontend.SetProof.Search.Reflection.Operation.Forward.Joint.Lookup.Listing.SeedTests
end
