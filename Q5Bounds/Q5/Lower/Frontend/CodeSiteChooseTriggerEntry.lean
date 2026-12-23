import Q5Bounds.Q5.Lower.Frontend.CodeSiteChooseTriggerLate
import Q5Bounds.Q5.Lower.Frontend.CodeSiteChooseMeetProject

/-! Transfer order-table entries to mixed comparisons and back. -/
noncomputable section
namespace Q5Bounds.Frontend.SetProof.Prepared.Bearing.HeadSite.Five.Mixing
open Q5Bounds.Q5.Lower
open LaverWA0 VonNeumannArithmetic
open CodeInduction CodeInduction.ForcedFinish
open GraphKit
open Force (Pf get pad ap)
open Q5Bounds.Frontend.SetProof.Order
open Order.Compose
variable {n m d : Nat} {Γ : List (HF.Formula n)} {Δ : List (HF.Formula m)}
  {Ω : List (HF.Formula 1)} {f : Fin 19 → Fin n} {b x c L N : Fin n}

open GraphKit.Orders (stepF)
open Q5Bounds.Frontend.SetProof.Decide
variable {M V H B D η e w τ i p y a δ T g t ρ U C : Fin n} {Q : HF.Formula n}

open PinBuild
variable {s r j u h X q z Y W : Fin n}

open private Five.atHistory from Q5Bounds.Q5.Lower.Frontend.CodeSiteChooseUp
open private Order.recordFits from Q5Bounds.Q5.Lower.Frontend.CodeOrderCompose
open GraphKit.Orders (relationF)
variable {S R : Fin n}

private theorem inTarget (scope : Force.extend f (context (setupTheory Ω)) Γ)
    (src : Five.Table Γ B R s) (dst : Five.Table Γ D S δ)
    (sd : Pf Γ (entry (f 10) s δ) 512)
    (hp : Pf Γ (.mem p B) 0) (edge : Pf Γ (entry (f 10) p y) 0) :
    Pf Γ (.mem y D) (2^161) := by
  have u := ap (readCarrier src.carrier p).1 hp
  have v := Five.writeOrder scope src.order u u
  have w := transportOrder scope src dst sd edge (pad edge (by decide)) (pad v (by decide))
  let P := entry S y y
  have h := Five.liveRight (x:=y) (y:=y) (w:=S) (((groundAt Ω).map scope).equality.push P)
    (extra P dst.carrier) (extra P dst.order) (get List.mem_cons_self)
  exact pad (h.inlineProof w) (by decide)

private theorem readEdge (scope : Force.extend f (context (setupTheory Ω)) Γ)
    (top : Stage Γ g δ V) (dst : Five.Table Γ D S δ)
    (m : Pf Γ (entry S t y) 0) : Pf Γ (stepF g δ t y) (2^231) := by
  let P := relationF δ t y
  have i := Joint.push Γ P
  have h := Five.atHistory (x:=t) (y:=y) (Force.comp scope i)
    (pad (extra P top.regular) (by decide)) (pad (extra P top.history) (by decide))
    (get List.mem_cons_self)
  exact pad (h.inlineProof (Five.readOrder scope dst.order m)) (by decide)

private theorem writeEdge (scope : Force.extend f (context (setupTheory Ω)) Γ)
    (top : Stage Γ g δ V) (dst : Five.Table Γ D S δ)
    (hy : Pf Γ (.mem y D) (2^161)) (step : Pf Γ (stepF g δ t y) (2^234)) :
    Pf Γ (entry S t y) (2^235) := by
  have v := Order.introduce (top.history.andI step (Order.recordFits g δ t y))
  have q := ap (readCarrier dst.carrier y).1 hy
  exact pad (Five.writeOrder scope dst.order v (pad q (by decide))) (by decide)

end Q5Bounds.Frontend.SetProof.Prepared.Bearing.HeadSite.Five.Mixing
end
