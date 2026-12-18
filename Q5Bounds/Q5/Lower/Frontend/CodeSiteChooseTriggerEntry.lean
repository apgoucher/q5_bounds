import Q5Bounds.Q5.Lower.Frontend.CodeSiteChooseTriggerLate
import Q5Bounds.Q5.Lower.Frontend.CodeSiteChooseMeetProject

/-! # From order-table entries to a mixed comparison and back

Membership of the image is recovered using the diagonal entry of the
source order. Consequently the final trigger has exactly its advertised
seven premises, with no extra side condition on the image. -/
noncomputable section
namespace Q5Bounds.Frontend.SetProof.Prepared.Bearing.HeadSite.Five.Mixing
open Q5Bounds.Q5.Lower
open LaverWA0 VonNeumannArithmetic
open CodeInduction CodeInduction.ForcedFinish
open SetArithmetic (rename two three)
open GraphKit
open Force (Pf get carry pad ap)
open private Line.rename_comp Line.rename_and Line.rename_ex Line.rename_number
  from Q5Bounds.Q5.Lower.Frontend.CodeLineTheory
open Q5Bounds.Frontend.SetProof.Order
open Order.Compose
open Q5Bounds.Theory (ordinalFormula)
variable {n m d : Nat} {Γ : List (HF.Formula n)} {Δ : List (HF.Formula m)}
  {Ω : List (HF.Formula 1)} {f : Fin 19 → Fin n} {b x c L N : Fin n}

open Q5Bounds.Choice.SetForcing.Term (rowF hasF unionF)
open Q5Bounds.Choice.SetForcing.Certificate (tripleF)
open GraphKit.Orders (stepF dep_fire inLevelF cutF dep_cut)
open Q5Bounds.Frontend.SetProof.Decide
open Atoms.Equation (Unions)
open private Q5Bounds.Choice.SetForcing.Term.fireF from Q5Bounds.Choice.TermTest
local notation "fires" => Q5Bounds.Choice.SetForcing.Term.fireF
variable {M V H B D η e w τ i p y a δ T g t ρ U C : Fin n} {Q : HF.Formula n}

open GraphKit.Orders (coordinateF dep_coord dep_in regularF dep_step dep_con)
open PinBuild
variable {s r j u h X q z Y W : Fin n}
open private Five.inRank Five.fixedLow Five.gaps from Q5Bounds.Q5.Lower.Frontend.CodeSiteChooseRight
open private Five.currentPair from Q5Bounds.Q5.Lower.Frontend.CodeSiteChooseMono

open Q5Bounds.Choice.SetForcing.Term (consistentF)
open GraphKit.Orders (limitStage)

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

private theorem atTrigger (scope : Force.extend f (context (setupTheory Ω)) Γ)
    (top : Stage Γ g δ V) (src : Five.Table Γ B R s) (dst : Five.Table Γ D S δ)
    (sd : Pf Γ (entry (f 10) s δ) 512)
    (hp : Pf Γ (.mem p B) 0) (edge : Pf Γ (entry (f 10) p y) 0)
    (tm : Pf Γ (entry S t M) 0) (tp : Pf Γ (entry S t p) 0) (tb : Pf Γ (entry S t b) 0)
    (ask : ∀ {Δ : List (HF.Formula n)}, Force.extend id Γ Δ → Pf Δ (.mem y D) 0 →
      Pf Δ (stepF g δ t M) 0 → Pf Δ (stepF g δ t p) 0 → Pf Δ (stepF g δ t b) 0 →
      Pf Δ (stepF g δ t y) (2^232)) : Pf Γ (entry S t y) (2^235) := by
  let A := HF.Formula.mem y D
  let H := stepF g δ t M
  let J := stepF g δ t p
  let L := stepF g δ t b
  let i := Force.comp (Joint.push Γ A)
    (Force.comp (Joint.push _ H) (Force.comp (Joint.push _ J) (Joint.push _ L)))
  have h := ask i (get (.tail _ (.tail _ (.tail _ List.mem_cons_self))))
    (get (.tail _ (.tail _ List.mem_cons_self))) (get (.tail _ List.mem_cons_self))
    (get List.mem_cons_self)
  have hy := inTarget scope src dst sd hp edge
  have a := h.inlineProof (extra J (extra H (extra A (readEdge scope top dst tb))))
  have c := a.inlineProof (extra H (extra A (readEdge scope top dst tp)))
  have j := (c.inlineProof (extra A (readEdge scope top dst tm))).inlineProof hy
  exact writeEdge scope top dst hy (pad j (by decide))

end Q5Bounds.Frontend.SetProof.Prepared.Bearing.HeadSite.Five.Mixing
end
