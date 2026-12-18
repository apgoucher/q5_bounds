import Q5Bounds.Q5.Lower.Frontend.CodeHeadShortTag
import Q5Bounds.Q5.Lower.Frontend.CodeHeadBoundsCloseDeny
import Q5Bounds.Q5.Lower.Frontend.CodeHeadBoundsRows
import Q5Bounds.Q5.Lower.Frontend.CodeHeadShortEarlier

/-! A forced history has only one value at each argument. To disprove a
local denial of equality, refine once to expose the functionality clause.
Both entries persist to that condition, so functionality contradicts the denial. -/
set_option pp.maxSteps 1500
noncomputable section
namespace Q5Bounds.Frontend.SetProof.Search.Reflection.Operation.Forward.Joint.Lookup.Listing.Power.Recode.Common
open Q5Bounds.Q5.Lower
open LaverWA0 VonNeumannArithmetic
open CodeInduction CodeInduction.ForcedFinish
open SetArithmetic (two three)
open Force (Pf Site pad ap carryValid carryEdge comp)
open Atoms.EqLogic (eqAt)
open GraphCollect.Assemble.Gap.Early.Index.DC.First
open HeadForcing HeadForcing.Dependent HeadForcing.Dependent.Transition
open private Normal.supplies from Q5Bounds.Q5.Lower.Frontend.CodeHeadBoundsRows

variable {n d : Nat} {Γ : List (HF.Formula n)} {w : Site n}
    {p κ X s i x y : Fin n}

private theorem fromEq {ρ : Fin 6 → Fin n}
    (h : Pf Γ (tr p w.carrier w.order ρ (.eq 1 0)) d) :
    Pf Γ (eqAt w p (ρ 1) (ρ 0)) d := h

attribute [local irreducible] Q5Bounds.Choice.SetForcing.Atomic.translate

private def uniqueRow : HF.Formula 6 :=
  .imp (entry 3 2 1) (.imp (entry 3 2 0) (.eq 1 0))

private theorem atEntry (O : Force.Preorder Γ w) (vp : Pf Γ (Force.valid w p) 512)
    (one : Pf Γ (tr p w.carrier w.order (three s κ X) (functional 0)) (2^240))
    (left : Pf Γ (Link w p s i x) d) (right : Pf Γ (Link w p s i y) d) :
    Pf Γ (eqAt w p x y) (max d (2^240)+32) := by
  have a := everyAt (φ:=.all (.all uniqueRow)) (by decide +kernel) one i
  have b := everyAt (φ:=.all uniqueRow) (by decide +kernel) a x
  have c := everyAt (φ:=uniqueRow) (by decide +kernel) b y
  let ρ : Fin 6 → Fin n := Fin.cases y (Fin.cases x (Fin.cases i (three s κ X)))
  have hx : Pf Γ (tr p w.carrier w.order ρ (entry 3 2 1)) d := by
    rw [Short.linkSlots (w:=w)]; exact left
  have hy : Pf Γ (tr p w.carrier w.order ρ (entry 3 2 0)) d := by
    rw [Short.linkSlots (w:=w)]; exact right
  have pp := ap (O.refl p) vp
  have l := applyAt (σ:=ρ) (a:=entry 3 2 1) (b:=.imp (entry 3 2 0) (.eq 1 0))
    (by decide +kernel) c vp pp hx
  have r := applyAt (by decide +kernel) l vp pp hy
  exact pad (fromEq (w:=w) (ρ:=ρ) r) (by omega)

theorem historyUnique (C : Short.Rules Γ w)
    (vp : Pf Γ (Force.valid w p) 512)
    (hist : Pf Γ (History w p κ X s) (2^245))
    (left : Pf Γ (Link w p s i x) (2^245))
    (right : Pf Γ (Link w p s i y) (2^245)) :
    Pf Γ (eqAt w p x y) (2^246) := by
  unfold eqAt
  refine pad (Decide.regular (d:=2^245+3500) (σ:=two x y) C.A vp (.eq 0 1)
    (by decide) ?_) (by decide)
  intro m Δ f k q vq qp no
  rw [SetArithmetic.two_map] at no
  have O := C.O.map k
  have h := refineHistory O (carryValid k vp) vq (pad qp (by decide)) (carryHistory k hist)
  change Pf Δ (tr q (f w.carrier) (f w.order) (three (f s) (f κ) (f X))
    (andF (functional 0) (andF Normal.supplies Normal.noStrays))) _ at h
  refine pad (openBoth (e:=2^245+3300) O vq (.every (.every (.every .arrow)))
    (by decide +kernel) h ?_) (by decide)
  intro l Θ g j r vr rq one _
  rw [SetArithmetic.three_map] at one
  have J := O.map j
  have vr' := pad vr (by decide : 0 ≤ 512)
  have pq := carryValid j vq
  have below {b : Fin n} (link : Pf Γ (Link w p s i b) (2^245)) :=
    let middle := Short.belowLink O (carryValid k vp) vq (pad qp (by decide)) (Short.carryLink k link)
    Short.belowLink J pq vr' rq (Short.carryLink j middle)
  have eq := atEntry J vr' one (below left) (below right)
  have reject := Decide.carryNotEq (w:=w.map f) j no
  exact pad (Decide.denyEq vr' rq reject eq) (by decide)

end Q5Bounds.Frontend.SetProof.Search.Reflection.Operation.Forward.Joint.Lookup.Listing.Power.Recode.Common
end
