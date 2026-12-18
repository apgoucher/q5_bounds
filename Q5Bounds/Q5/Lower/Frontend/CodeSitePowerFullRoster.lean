import Q5Bounds.Q5.Lower.Frontend.CodeSiteWindowRoster
import Q5Bounds.Q5.Lower.Frontend.CodeSitePowerRunRule
import Q5Bounds.Q5.Lower.Frontend.CodeHeadLocal

/-! # Answering the full history demand at a low cut

The projected condition supplies the common lower bound and its
roster. The history identifies the dense sets indexed below it.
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
open Decide
open Measure.Pinned (targetSite)
open Prepared.Bearing.HeadSite (expanded)
variable {n m d e : Nat} {Γ : List (HF.Formula n)} {Δ : List (HF.Formula m)}
  {w : Site n} {f : Fin n → Fin m} {Ω : List (HF.Formula 1)}
  {U W M x y c p j q a l H s t r v u θ β : Fin n} {α : Fin 19 → Fin n}

variable {b g z h i σ : Fin n}
variable {C R κ X D B T : Fin n}
open GraphKit.Orders (cutF)
open Order.Compose (small)
open HeadForcing.Dependent.Transition (mapTable)
open GraphCollect.Assemble.Gap.Early.Index.DC.First (chainJoin)
attribute [local irreducible] Q5Bounds.Choice.SetForcing.Atomic.translate

theorem DensePast.map {w W : Site n} (a : DensePast Γ w W u σ y i z v)
    (j : Force.extend f Γ Δ) :
    DensePast Δ (w.map f) (W.map f) (f u) (f σ) (f y) (f i) (f z) (f v) :=
  fun k => a (comp j k)

theorem Query.reply (h : Query Ω Γ α θ H u β M t y σ C R κ p X D)
    (vv : Pf Γ (.mem v C) 512) (vz : Pf Γ (Force.valid (targetSite α) z) 512)
    (cut : Pf Γ (cutF z θ v) 512) (first : Pf Γ (edge (targetSite α) z t) (2^244))
    (past : DensePast Γ ⟨C,R,α 16⟩ (targetSite α) u σ y σ z v)
    (answer : AtLength Γ (targetSite α) u H σ t y (2^248+1)) :
    Pf Γ .bot (2^248+2^112) := by
  let L := cutF z θ v
  have l := Force.addContext Γ L
  have k := h.map l
  have a : LowTag.Cut (L :: Γ) z θ H v :=
    ⟨k.zone.lo,⟨get List.mem_cons_self,small (GraphKit.Orders.dep_cut ..)⟩,k.start.cut.incl⟩
  obtain ⟨mv,lv,link⟩ := a.projects (w:=targetSite α) k.zone.hi k.zone.lt
    k.zone.table k.zone.pair (carryValid l vz)
  let P := HF.Formula.mem v H
  let V := Force.valid (targetSite α) v
  let E := edge (targetSite α) z v
  let D' := edge (targetSite α) z t
  have i : Force.extend id (L :: Γ) (D' :: E :: V :: P :: L :: Γ) := Atoms.EqLogic.keep fun _ e =>
    .tail _ (.tail _ (.tail _ (.tail _ e)))
  have j := comp l i
  have c := h.map j
  have h₁ : Pf (D' :: E :: V :: P :: L :: Γ) V 512 :=
    get (.tail _ (.tail _ List.mem_cons_self))
  have h₂ : Indexed (D' :: E :: V :: P :: L :: Γ) (targetSite α) u H σ y z v :=
    c.indexed (carry j vv) (v:=v) h₁ (DensePast.map past j)
  have done := answer j z v (get List.mem_cons_self) ⟨carryValid j vz,h₁,
    get (.tail _ (.tail _ (.tail _ List.mem_cons_self))),get (.tail _ List.mem_cons_self),
    c.agreement,c.roster,h₂⟩
  have k₁ := Order.Compose.Joint.GuardRow.cutHere (P:=D')
    (Order.extra E (Order.extra V (Order.extra P (Order.extra L first))))
    (of_decide_eq_true rfl) (of_decide_eq_true rfl) done
  have k₂ := k₁.inlineProof (Order.extra V (Order.extra P link))
  exact pad (((k₂.inlineProof (Order.extra P lv)).inlineProof mv).inlineProof cut) (by decide)

theorem HistoryClosure.full (hc : HistoryClosure Ω) (ok : GoodRun Ω) : FullClosure Ω := by
  intro n Γ α θ H u β M t y σ C R κ p X D U B T h names m Δ f i q bound r s vq qp tbl run ans
  have k := h.map i
  refine pad (HeadForcing.Dependent.parts (κ:=f κ) (X:=f X) (R:=r) (u:=s)
    (e:=2^248+2^244+2^112) k.order (pad vq (by decide)) run ?_) (by unfold returnBudget; decide)
  intro k' Θ g j v vv vq' seq law
  have e := comp i j
  have a := h.map e
  have b := names.map e
  have vc : Pf Θ (.mem v (g (f C))) 512 := pad vv (by decide)
  have vp := chainJoin a.order a.start.low (carry j (pad vq (by decide : 0 ≤ 512)))
    vc vq' (carryEdge (w:=⟨f C,f R,f (α 16)⟩) j qp)
  have vp' : Pf Θ (entry (g (f R)) v (g (f p))) (2^239+18) := pad vp (by decide)
  rw [show (g ∘ Fin.cases s (three r (f X) (f κ))) =
      Fin.cases (g s) (three (g r) (g (f X)) (g (f κ))) from
    funext (Fin.cases rfl (Fin.cases rfl (Fin.cases rfl (Fin.cases rfl fun k => k.elim0))))] at law
  have table := mapTable (w:=⟨f C,f R,f (α 16)⟩) (κ:=f κ) (X:=f X)
    (U:=f U) (B:=f B) (T:=f T) (t:=f D) tbl j
  have yes := ok a b v (g bound) (g r) (g s) vc vp' table seq law
  refine pad (hc (e:=2^248+2^112) a b _ _ _ _ (.inr rfl) a.slice.choice.input vc vp'
    (pad seq (by decide)) yes ?_) (by unfold moveBudget; decide)
  intro o Ξ l z₁ z lower past
  exact (a.map z₁).reply (carry z₁ vc) lower.valid lower.project lower.first past
    (AtLength.map ans (comp j z₁))

theorem HistoryClosure.byRows (hc : HistoryClosure Ω) (ok : GoodRun Ω) : ByRows Ω :=
  byClosure hc.short (hc.full ok)

end Q5Bounds.Frontend.SetProof.Search.Reflection.Operation.Forward.Joint.Lookup.Listing.Power.Recode.Common
end
