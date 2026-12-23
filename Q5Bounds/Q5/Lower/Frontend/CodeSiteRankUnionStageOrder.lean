import Q5Bounds.Q5.Lower.Frontend.CodeSiteRankUnionStageBase
import Q5Bounds.Q5.Lower.Frontend.CodeSiteChooseRight
import Q5Bounds.Q5.Lower.Frontend.CodeSiteChoose
import Q5Bounds.Q5.Lower.Frontend.ForcingJointSub
import Q5Bounds.Q5.Lower.Frontend.ForcingJointThrough
import Q5Bounds.Q5.Lower.Frontend.CodeJointHeadChoice

/-! # Recover the order and the regular cutoffs from the nineteen slots

Project the final table from the literal diagram at height 48.
The anchor supplies both the last height and the limit-stage property
of the first index. The latter provides arbitrarily large regular
cutoffs below the height of the listed universe.
-/
noncomputable section
namespace Q5Bounds.Frontend.SetProof.Search.Reflection.Operation.Forward.Joint.Lookup.Listing.Union
open Q5Bounds.Q5.Lower
open LaverWA0 VonNeumannArithmetic
open CodeInduction
open SetArithmetic (rename two)
open GraphKit (depth depth_and depth_ex depth_rename)
open Order.Compose (Hit Goal done level)
open Force (Pf K T Site named get ap pad carry comp)
open Decide
open Decide.CheckSeparation (describe takeTest useFilter carryDescription)
open private Line.rename_and Line.rename_ex Line.rename_comp
  from Q5Bounds.Q5.Lower.Frontend.CodeLineTheory
variable {n m d h : Nat} {Γ : List (HF.Formula n)} {Δ : List (HF.Formula m)}
  {w : Site n} {f : Fin n → Fin m} {Ω : List (HF.Formula 1)}
  {W κ L b M U x y c p : Fin n} {q : HF.Formula n}
open Measure.Pinned (targetSite)
open Prepared.Bearing.HeadSite (expanded)
open Atoms.EqLogic (memAt active)
variable {α : Fin 19 → Fin n} {s r t z u v a j : Fin n}
variable {θ J : Fin n}

open Prepared (shiftSlots)
open Prepared.Bearing (anchor terminal)
open Prepared.Bearing.HeadSite (graphSlots)
open GraphKit (Premise.atIndex)
open Order.Compose.Joint.Ordinals (tableAt headClosed frameOf)
open private Order.Given Order.Given.mk Order.Given.left Order.Given.right
  Order.Given.split Order.Given.pf from Q5Bounds.Q5.Lower.Frontend.CodeOrderRegular
open private Prepared.Bearing.anchorDepth from Q5Bounds.Q5.Lower.Frontend.ForcingBearing
open private Prepared.Bearing.Pin.stages from Q5Bounds.Q5.Lower.Frontend.ForcingBearingPack
open private Prepared.Bearing.HeadSite.Five.lowTagLaw
  from Q5Bounds.Q5.Lower.Frontend.CodeSiteChoose

private theorem limits {j : Fin 8 → Fin n} (h : Pf Γ (rename j anchor) 0) :
    Pf Γ (Head.limitAt (j 1)) 96 := by
  have i := Order.Given.mk h ((depth_rename j anchor).le.trans (Prepared.Bearing.anchorDepth.trans (by decide)))
  have u := Order.Given.left (Order.Given.split i)
  have t := Order.Given.left (Order.Given.split (Order.Given.left (Order.Given.split u)))
  rw [GraphKit.Premise.atIndex,Line.rename_comp] at t
  exact Order.Given.pf (Order.Given.right (Order.Given.split t))

private theorem tables (Ω : List (HF.Formula 1)) :
    Pf (expanded Ω) (tableAt id) 48 := by
  have i : Force.extend (shiftSlots 14 5) (Prepared.Bearing.HeadSite.diagram Ω) (expanded Ω) :=
    fun _ h => .tail _ (List.mem_map_of_mem h)
  have p : Pf (Prepared.Bearing.HeadSite.diagram Ω) Prepared.Bearing.HeadSite.data 0 :=
    get List.mem_cons_self
  have h := Order.Given.mk p Prepared.Bearing.HeadSite.dataDepth
  exact carry i (Order.Given.pf (Order.Given.left (Order.Given.right h)))

theorem projectionLaw (e : Force.extend α (expanded (target (site Ω))) Γ) :
    Order.closed n LowTag.law ∈ Γ := by
  have c := (headClosed (setupTheory (Prepared.Bearing.HeadSite.Five.initial (site Ω)))).map e
  exact c _ (setupKept (Prepared.Bearing.HeadSite.Five.lowTagLaw (site Ω)))

theorem withOrder (e : Force.extend α (expanded (target (site Ω))) Γ)
    (E : Order.EqEnv Γ)
    (body : ∀ {Δ}, Force.extend id Γ Δ → Pf Δ (Head.limitAt (α 6)) 0 →
      Order.Frame Δ (α 11) (α 14) (α 15) → Pf Δ .bot d) : Pf Γ .bot (d+2048) := by
  let P := rename (α ∘ graphSlots) anchor
  let Q := tableAt α
  let R := Order.atHeight (α 11)
  let S := Head.limitAt (α 6)
  have t := carry e (tables _)
  rw [tableAt,Line.rename_comp] at t
  have a := carry e (Prepared.Bearing.HeadSite.asAnchor (Prepared.Bearing.HeadSite.full _))
  rw [Line.rename_comp] at a
  have h : Pf (P :: Γ) P 0 := get List.mem_cons_self
  have l : Pf Γ S (384+96) := (limits (j:=α ∘ graphSlots) h).inlineProof a
  have b : Pf Γ R (384+144) :=
    (Prepared.Bearing.Pin.stages (a:=α ∘ graphSlots) (E.push P) h).1.inlineProof a
  let Ξ := S :: R :: Q :: Γ
  have k : Force.extend id Γ Ξ :=
    Atoms.EqLogic.keep fun _ u => .tail _ (.tail _ (.tail _ u))
  have o : Order.Frame Ξ (α 11) (α 14) (α 15) :=
    frameOf α (get (.tail _ List.mem_cons_self)) (get (.tail _ (.tail _ List.mem_cons_self)))
  have r := body k (get List.mem_cons_self) o
  exact pad (((r.inlineProof (Order.extra R (Order.extra Q l))).inlineProof
    (Order.extra Q b)).inlineProof t) (by omega)

end Q5Bounds.Frontend.SetProof.Search.Reflection.Operation.Forward.Joint.Lookup.Listing.Union
end
