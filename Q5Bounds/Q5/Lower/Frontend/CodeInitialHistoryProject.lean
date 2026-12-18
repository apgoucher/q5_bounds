import Q5Bounds.Q5.Lower.Frontend.CodeSetFacts
import Q5Bounds.Q5.Lower.Frontend.CodeInitialHistoryLifts
import Q5Bounds.Q5.Lower.Frontend.CodeInitialHistoryContainsRows
import Q5Bounds.Q5.Lower.Frontend.CodeHeadShortProjectOrder

/-! # Projecting a later comparison with an earlier condition

The right condition is already below the first height. Its restriction
is itself. This lets us use the comparison of two cut conditions
with the original right condition as the target. -/
noncomputable section
namespace Q5Bounds.Frontend.SetProof.GraphCollect.Assemble.Gap.Early.Index.DC.Exclusion.PathName.Enumeration
open Q5Bounds.Q5 Q5Bounds.Q5.Lower
open LaverWA0 VonNeumannArithmetic
open CutoffCompactness ScopeCalculus MoveLive
open CodeInduction
open CodeInduction.Quot
open SetArithmetic (three)
open GraphKit (depth depth_rename)
open GraphKit.Premise (atIndex)
open Force (Site Pf K pad comp carry carryValid checkAt edge)
open GroundRules (Ready Rule)
open Source.Forcing.Realize.Critical
open HeadForcing.Dependent.Transition
open Q5Bounds.Theory (ordinalFormula)
open DC.First (tr)

variable {n m : Nat} {Γ : List (HF.Formula n)} {Δ : List (HF.Formula m)}
  {f : Fin n → Fin m} {Φ : List (HF.Formula 7)}
  {w : Site n} {q η t B Y X F S σ p : Fin n}

  {α : Fin 7 → Fin n} {d : Nat}
  {x r C T C' B' r' x' z y h : Fin n}

open GraphKit.Orders (cutF relationF)
open Force (get ap carryEdge)
open Prepared.Bearing.HeadSite
open Short.Projected (regular siteGround)
open private Pin.existsAt from Q5Bounds.Q5.Lower.Frontend.ForcingBearingStep
open private Five.fixedLow from Q5Bounds.Q5.Lower.Frontend.CodeSiteChooseRight
open private Exclusion.cut from Q5Bounds.Q5.Lower.Frontend.CodeInitialExclusionSite

namespace Scope

variable (s : Scope Γ α p t η r x C B T C' B' r' x' q)
include s

theorem cutSelf (vy : Pf Γ (.mem y C) 512) : Pf Γ (cutF y (α 5) y) (2^101) := by
  have diag := ap (PinBuild.readCarrier (s:=α 5) (B:=C) (pad s.low.carrier (by decide)) y).1 vy
  exact Five.fixedLow (siteGround s.low)
    (pad (s.graph.toCore.ord s.graph.first) (by decide))
    (pad (Hierarchy.FirstHead.inFirst (s:=α 5) (x:=y) (y:=y) diag) (by decide))

theorem edgeDown (_vz : Pf Γ (.mem z C') 512) (vy : Pf Γ (.mem y C) 512)
    (_vh : Pf Γ (.mem h C) 512) (sl : Pf Γ (cutF z (α 5) h) 512)
    (e : Pf Γ (entry B' z y) (2^245)) : Pf Γ (entry B h y) (2^246) := by
  exact pad (with_facts i keep [crit := s.graph.toCore.critical, later := s.validLater vy,
      left := sl, right := s.cutSelf vy, row := e] =>
    Short.Projected.projectEdge (w:=⟨C,B,q⟩) (W:=⟨C',B',q⟩) (κ:=α 5) (δ:=α 6)
      (y:=z) (z:=y) (q:=h) (v:=y) (s.low.map i) (s.high.map i)
      (get crit) (get later) (keep vy) (get row) (get left) (get right)) (by decide)

theorem project (vz : Pf Γ (.mem z C') 512) (vy : Pf Γ (.mem y C) 512)
    (e : Pf Γ (entry B' z y) (2^245))
    (go : ∀ {m} {Δ : List (HF.Formula m)} {f : Fin n → Fin m}, Force.extend f Γ Δ →
      ∀ h, Pf Δ (.mem h (f C)) 512 → Pf Δ (cutF (f z) (f (α 5)) h) 512 →
      Pf Δ (entry (f B) h (f y)) (2^245) → Pf Δ .bot d) :
    Pf Γ .bot (max d (2^247)+2^243) := by
  let L := HF.Formula.mem (α 5) (α 6)
  let V := HF.Formula.mem z C'
  have i := comp (Force.addContext Γ L) (Force.addContext (L :: Γ) V)
  have lt : Pf (V :: L :: Γ) L 0 := get (.tail _ List.mem_cons_self)
  have point : Pf (V :: L :: Γ) V 0 := get List.mem_cons_self
  have g : PinBuild.CutData (V :: L :: Γ) C C' (α 5) (α 6) :=
    Short.Projected.cutData (w:=⟨C,B,q⟩) (W:=⟨C',B',q⟩) (s.low.map i) (s.high.map i) lt
  have ex := Pin.existsAt g.ground g.reg g.big (pad lt (by decide)) z
  refine pad (Exclusion.cut s.graph.toCore.critical (of_decide_eq_true rfl)
    (Exclusion.cut (Order.extra L vz) (of_decide_eq_true rfl)
      (Five.Mixing.withCutAt (Q:=.bot) (d:=max d (2^246)+12) ex (of_decide_eq_true rfl)
        ?_))) (by omega)
  intro m Δ f j h ch
  have k := comp i j
  have vh := (g.map j).point (carry j point) ch
  let A := HF.Formula.mem h (f C)
  let D := entry (f B) h (f y)
  have l := Force.addContext Δ A
  have u := comp k l
  have e' := (s.map u).edgeDown (z:=f z) (y:=f y) (h:=h) (carry u vz)
    (carry u vy) (get List.mem_cons_self) (Order.extra A (pad ch (by decide))) (carry u e)
  have step := Force.addContext (A :: Δ) D
  have c := go (comp u step) h (get (.tail _ List.mem_cons_self))
    (Order.extra D (Order.extra A (pad ch (by decide)))) (get List.mem_cons_self)
  exact pad (Exclusion.cut vh (of_decide_eq_true rfl)
    (Exclusion.cut e' (of_decide_eq_true rfl) c)) (by omega)

end Scope

end Q5Bounds.Frontend.SetProof.GraphCollect.Assemble.Gap.Early.Index.DC.Exclusion.PathName.Enumeration
end
