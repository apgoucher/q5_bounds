import Q5Bounds.Q5.Lower.Frontend.CodeSitePowerCommonSite
import Q5Bounds.Q5.Lower.Frontend.CodeHeadCheck

/-! # Projecting a live query into the head order

The working head starts at t restricted to θ. We retain that cut,
membership in the stage, and validity at both the small and large
orders. The ground check names are for the full carrier and t.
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
open Atoms.EqLogic (eqAt memAt carryEq carryActive)
open Foundation (carryMem)
open Decide
open Measure.Pinned (targetSite)
open Prepared.Bearing.HeadSite (expanded)
variable {n m d e : Nat} {Γ : List (HF.Formula n)} {Δ : List (HF.Formula m)}
  {w : Site n} {f : Fin n → Fin m} {Ω : List (HF.Formula 1)}
  {U W M x y c p j q a l H s t r v u θ β : Fin n} {α : Fin 19 → Fin n}
local notation "op" => VonNeumannArithmetic.ordered

open Order.Compose (small)
open Transversal (assigned assignedMap assignedSize)
open private Line.rename_and Line.rename_ex Line.rename_comp
  from Q5Bounds.Q5.Lower.Frontend.CodeLineTheory
open private Union.opening from Q5Bounds.Q5.Lower.Frontend.CodeSiteRankUnionStageCutoff
variable {b g z h i σ j' : Fin n}
open Source.Forcing.Realize (goodHead dcOrder allForceDC)
open GraphKit.Orders (carrierF edgeF coordinateF regularF)
open Prepared.Bearing.HeadSite (orderBody atCoordinate)
open private Order.Given Order.Given.mk Order.Given.pf Order.Given.size Order.Given.left
  Order.Given.right Order.Given.split Order.space from Q5Bounds.Q5.Lower.Frontend.CodeOrderRegular
variable {C R κ : Fin n}
open Order.Compose (renReg ordOfReg)
open GraphKit.Orders (cutF relationF)
open Prepared.Bearing.HeadSite.PinBuild (readCarrier diagonalCut)
open Force (checkAt)
open HeadForcing (Checks withCheck)
open Greatest.Permutation.Mixed (carryLaw)
variable {N X D : Fin n}
open private Order.spec from Q5Bounds.Q5.Lower.Frontend.CodeSetOrderRead

structure Start (Γ : List (HF.Formula n)) (w : Site n) (θ H t p C X D : Fin n) : Prop where
  cut : LowTag.Cut Γ t θ H p
  small : Pf Γ (.mem p H) (2^108)
  valid : Pf Γ (Force.valid w p) 512
  tag : Pf Γ (edge w t p) (2^239)
  low : Pf Γ (.mem p C) 512
  space : Pf Γ (checkAt X w.carrier) 0
  point : Pf Γ (checkAt D t) 0

theorem Start.map (a : Start Γ w θ H t p C X D) (i : Force.extend f Γ Δ) :
    Start Δ (w.map f) (f θ) (f H) (f t) (f p) (f C) (f X) (f D) :=
  ⟨a.cut.map i,carry i a.small,carryValid i a.valid,carryEdge i a.tag,
    carry i a.low,carryCheck i a.space,carryCheck i a.point⟩

private theorem validLow (Z : Region Γ w θ H b M) (S : Slice Γ θ β σ C R κ)
    (vt : Pf Γ (Force.valid w t) 512) (l : LowTag.Cut Γ t θ H p) :
    Pf Γ (.mem p C) (2^101) := by
  let P := relationF b t t
  let Q := cutF t θ p
  let J := HF.Formula.mem θ b
  let Ξ := J :: Q :: P :: Γ
  have i : Force.extend id Γ Ξ := Atoms.EqLogic.keep fun _ a => .tail _ (.tail _ (.tail _ a))
  have a := diagonalCut (Z.map i).env.ground (pad (Z.map i).lo.reg (by decide))
    (pad (Z.map i).hi.reg (by decide)) (get List.mem_cons_self)
    (x:=t) (a:=p) (get (.tail _ (.tail _ List.mem_cons_self))) (get (.tail _ List.mem_cons_self))
  have bound : depth carrierF ≤ 420 := (GraphKit.Orders.dep_relation 1 0 0).trans (by decide)
  have access := (Order.spec Z.table.carrier t bound).1
  rw [Order.renameCarrier] at access
  have diag : Pf Γ P 513 := ap access vt
  have d := ((a.inlineProof (Order.extra Q (Order.extra P Z.lt))).inlineProof
    (Order.extra P l.desc.pf)).inlineProof diag
  exact pad (ap (readCarrier (B:=C) (s:=θ) (pad S.choice.carrier (by decide)) p).2 d) (by decide)

theorem withStart (Z : Region Γ w θ H b M) (S : Slice Γ θ β σ C R κ)
    (low : Order.closed n LowTag.law ∈ Γ) (checks : Checks Γ)
    (vt : Pf Γ (Force.valid w t) 512)
    (go : ∀ {m} {Δ : List (HF.Formula m)} {f : Fin n → Fin m}, Force.extend f Γ Δ →
      ∀ p X D, Start Δ (w.map f) (f θ) (f H) (f t) p (f C) X D → Pf Δ .bot d) :
    Pf Γ .bot (d+2^109) := by
  refine pad (LowTag.withProjection (w:=w) (d:=d+2^102) Z.lo Z.hi Z.lt Z.table Z.pair low vt
    (of_decide_eq_true rfl) ?_) (by omega)
  intro m Δ f i p l small valid tag
  have v := validLow (Z.map i) (S.map i) (carryValid i vt) l
  let P := HF.Formula.mem p (f C)
  have j := Force.addContext Δ P
  have k := comp i j
  have r : Pf (P :: Δ) .bot (d+200) := by
    refine pad (withCheck (Q:=.bot) (d:=d+100) (checks.map k) (f w.carrier)
      (of_decide_eq_true rfl) ?_) (by omega)
    intro o Ξ g a X cx
    refine pad (withCheck (Q:=.bot) (d:=d) (checks.map (comp k a)) (g (f t))
      (of_decide_eq_true rfl) ?_) (by omega)
    intro s Φ h u D cd
    have z := comp j (comp a u)
    have live := carry (comp a u) (get (u:=P) (d:=512) List.mem_cons_self)
    have v₁ := carryValid (w:=w.map f) z valid
    have v₂ := carryEdge (w:=w.map f) (p:=p) (q:=f t) z tag
    have v₃ := carryCheck u cx
    exact go (comp i z) (h (g p)) (h X) D
      ⟨l.map z,carry z small,v₁,v₂,live,v₃,cd⟩
  exact pad (r.inlineProof v) (by omega)

end Q5Bounds.Frontend.SetProof.Search.Reflection.Operation.Forward.Joint.Lookup.Listing.Power.Recode.Common
end
