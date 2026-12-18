import Q5Bounds.Q5.Lower.Frontend.CodeSitePowerCommonPredense

/-! # Feed a single predensity deduction to both ranks

Every witness is retained at its original address. In particular, lifting
uses the actual low edge from the packet that carried the dense hit.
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

open Q5Bounds.Frontend.SetProof.Order
open Order.Compose
open GraphKit.Orders (cutF stepF regularF dep_cut dep_step dep_relation relationF)
open Atoms.Equation (Unions)
open Measure.Pinned (joint)
open private Line.rename_and Line.rename_ex Line.rename_comp
  from Q5Bounds.Q5.Lower.Frontend.CodeLineTheory
variable {b g z : Fin n}

open Greatest.Permutation.Mixed (carryLaw)

/-- Keep the witness of the existential, proving only the new body. -/
private theorem retain {P Q : HF.Formula (n+1)}
    (a : Hit Γ (ex P) d)
    (body : ∀ {Ξ : List (HF.Formula (n+1))}, Force.extend Fin.succ Γ Ξ →
      Hit Ξ P 0 → Goal Ξ Q e) : Goal Γ (ex Q) (max d (e+12)+48) := by
  intro sz
  have r := body (added P Γ) a.opened (by rw [depth_ex] at sz; omega)
  exact a.elim (e:=e+12) (done (r.exFresh (Order.fits sz))) sz

attribute [local irreducible] settled covers joint

private theorem completePacket (Z : Region Γ w θ H b M) (law : Order.closed n Order.Change.law ∈ Γ)
    (vr : Pf Γ (Force.valid w r) 512) (cut : Hit Γ (cutF r θ p) 24)
    (h : Hit Γ (packet w q y H j p a s) 0) :
    Goal Γ (details w q y H j r p a s) (2^227) := by
  unfold packet at h
  have l := Z.lift law vr cut h.left.left.pf (pad h.right.left.left.pf (by decide))
  have k := (done h.right.right.right.pf).leftRight (done l)
  have v := (done h.right.right.left.pf).leftRight k
  have t := (done h.left.pf).leftRight ((done h.right.left.pf).leftRight v)
  exact t.raise (by decide)

private theorem completeResponse (Z : Region Γ w θ H b M) (law : Order.closed n Order.Change.law ∈ Γ)
    (vr : Pf Γ (Force.valid w r) 512) (cut : Hit Γ (cutF r θ p) 24)
    (h : Hit Γ (choose w q y H j p) 58) :
    Goal Γ (response w q y H j r p) (2^228) := by
  unfold choose at h
  unfold response
  refine Goal.raise (d:=max 58 (max 0 (2^227+12)+48+12)+48) ?_ (by decide)
  refine retain (e:=max 0 (2^227+12)+48) h ?_
  intro Ξ i k
  refine retain (e:=2^227) k ?_
  intro Θ l v
  have g := comp i l
  have hi := carryValid g vr
  have c := cut.shiftCut g
  exact completePacket (q:=q.succ.succ) (y:=y.succ.succ) (a:=1) (s:=0)
    (j:=j.succ.succ) (p:=p.succ.succ) (Z.map g) (carryLaw g law)
    hi c v

private theorem atCondition (Z : Region Γ w θ H b M) (law : Order.closed n Order.Change.law ∈ Γ)
    (h : Hit Γ ((Force.valid w r).imp ((edge w r q).imp ((HF.Formula.mem j u).imp
      ((cutF r θ p).imp (choose w q y H j p))))) 54) :
    Goal Γ ((Force.valid w r).imp ((edge w r q).imp ((HF.Formula.mem j u).imp
      ((cutF r θ p).imp (response w q y H j r p))))) (2^228+8) := by
  let X := Force.valid w r
  let Y := edge w r q
  let U := HF.Formula.mem j u
  let C := cutF r θ p
  have i : Force.extend id Γ (C :: U :: Y :: X :: Γ) :=
    Atoms.EqLogic.keep fun _ k => .tail _ (.tail _ (.tail _ (.tail _ k)))
  have z := completeResponse (r:=r) (j:=j) (q:=q) (y:=y) (p:=p) (Z.map i)
    (carryLaw i law) (get (.tail _ (.tail _ (.tail _ List.mem_cons_self))))
    ⟨get List.mem_cons_self,small (dep_cut ..)⟩ h.start.start.start.start
  exact z.imp.imp.imp.imp

private theorem completeRows (Z : Region Γ w θ H b M) (law : Order.closed n Order.Change.law ∈ Γ)
    (h : Hit Γ (rows w q y u θ H) 48) :
    Goal Γ (meets w q y u θ H) (2^228+20) := by
  unfold rows at h
  have i := comp (Order.Compose.up Γ) (comp (Order.Compose.up _) (Order.Compose.up _))
  have z := atCondition (r:=2) (j:=1) (p:=0) (q:=q.succ.succ.succ)
    (y:=y.succ.succ.succ) (u:=u.succ.succ.succ) (Z.map i) (carryLaw i law)
    h.fresh.fresh.fresh
  exact z.all.all.all

theorem Region.complete (Z : Region Γ w θ H b M) (law : Order.closed n Order.Change.law ∈ Γ)
    (h : Pf Γ (predense w u θ H t y) (2^249)) :
    Pf Γ (claim w u θ H t y) (2^249+2^247) := by
  have k := Hit.mk h (small (predenseSize ..))
  unfold predense at k
  apply pad (d:=max (2^249) (2^229+12)+48) _ (by decide)
  have sz := small (claimSize w u θ H t y)
  unfold claim at sz ⊢
  refine retain (e:=2^229) k ?_ sz
  intro Ξ i h₁
  have v := completeRows (q:=0) (y:=y.succ) (u:=u.succ) (Z.map i) (carryLaw i law)
    h₁.right.right
  exact ((done h₁.left.pf).leftRight ((done h₁.right.left.pf).leftRight v)).raise (by decide)

/-- One refinement meeting the rows at the projected heads. -/
def Predensity (Ω : List (HF.Formula 1)) : Prop :=
  ∀ {n} {Γ : List (HF.Formula n)} {α : Fin 19 → Fin n},
    Force.extend α (expanded (target (site Ω))) Γ →
    ∀ {θ H u β M t y}, CheckRank.Frame Γ θ H → CheckRank.Frame Γ (α 11) M →
    Order.Frame Γ (α 11) (α 14) (α 15) →
    Pf Γ (.mem θ (α 11)) 24 → Pf Γ (.mem β θ) 24 → Pf Γ (bounded u β) 24 →
    Pf Γ (good θ) 48 → Pf Γ (Force.valid (targetSite α) t) 512 →
    Pf Γ (Force.named (targetSite α) y) 512 → Dense Γ (targetSite α) y →
    Pf Γ (predense (targetSite α) u θ H t y) (2^249)

theorem simultaneous (run : Predensity Ω) : Simultaneous Ω := by
  intro n Γ α e θ H u β M t y lo hi o lt b bd gh vt ly step
  obtain ⟨z,k⟩ := registered e lo hi o lt
  exact z.complete k (run e lo hi o lt b bd gh vt ly step)

end Q5Bounds.Frontend.SetProof.Search.Reflection.Operation.Forward.Joint.Lookup.Listing.Power.Recode.Common
end
