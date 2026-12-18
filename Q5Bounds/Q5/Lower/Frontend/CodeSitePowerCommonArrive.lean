import Q5Bounds.Q5.Lower.Frontend.CodeSitePowerCommonReturn

/-! # Return from an indexed meeting to a single deciding refinement

The base z need only be a small condition above q. Projection takes
every r below q to a small p below z. This allows the row assignment
and the indexed meeting to be used successively in the actual order.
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

open Greatest.Permutation.Mixed (carryLaw)
open GraphKit.Orders (cutF dep_cut)

attribute [local irreducible] ready covers assigned settled choose cutF

private theorem atCutPoint (Z : Region Γ w θ H b M)
    (law : Order.closed n Order.Change.law ∈ Γ) (low : Order.closed n LowTag.law ∈ Γ)
    (O : Force.Preorder Γ w) (D : Dense Γ w y) (R : Result Γ w u H σ y q z)
    (vr : Pf Γ (Force.valid w r) 512) (rq : Pf Γ (edge w r q) 512)
    (ju : Pf Γ (.mem j u) 48) (cut : Hit Γ (cutF r θ p) 24) :
    Pf Γ (choose w q y H j p) (2^248-2^240) := by
  have c : LowTag.Cut Γ r θ H p := ⟨Z.lo,cut,LowTag.proveAll Z.lo.ground low⟩
  obtain ⟨mem,vp,_⟩ := c.projects (w:=w) Z.hi Z.lt Z.table Z.pair vr
  have cmp : Activity.Compare Γ w H r p := c.compare (w:=w) Z.hi Z.lt Z.table Z.pair
  have rz := ap (ap (ap (ap (ap (O.trans z q r) R.vz) R.vq) vr) rq) R.link
  let A := Force.valid w p
  let B := edge w r z
  have i := Force.addContext Γ B
  have pz := cmp i z (carryValid i R.vz) (carry i R.low) (get List.mem_cons_self)
  have uv : Pf Γ (edge w p z) (2^241) := pad (pz.inlineProof rz) (by decide)
  have k := Force.addContext Γ A
  have ack := atSmall (Z.map k) (carryLaw k law) (O.map k) (Dense.map D k) (R.map k)
    (carryValid k vr) (carryEdge k rq) (carry k ju) (cut.shiftCut k)
    (carry k mem) (get List.mem_cons_self) (carryEdge k uv)
  exact pad (ack.inlineProof vp) (by decide)

private theorem asRow (Z : Region Γ w θ H b M)
    (law : Order.closed n Order.Change.law ∈ Γ) (low : Order.closed n LowTag.law ∈ Γ)
    (O : Force.Preorder Γ w) (D : Dense Γ w y) (R : Result Γ w u H σ y q z)
    (r j p : Fin n) :
    Goal Γ ((Force.valid w r).imp ((edge w r q).imp ((HF.Formula.mem j u).imp
      ((cutF r θ p).imp (choose w q y H j p))))) (2^248-2^240+8) := by
  let X := Force.valid w r
  let Y := edge w r q
  let U := HF.Formula.mem j u
  let C := cutF r θ p
  have k : Force.extend id Γ (C :: U :: Y :: X :: Γ) :=
    Atoms.EqLogic.keep fun _ l => .tail _ (.tail _ (.tail _ (.tail _ l)))
  have h := atCutPoint (r:=r) (j:=j) (p:=p) (Z.map k) (carryLaw k law)
    (DecoderArithmetic.Values.closedMap k low) (O.map k) (Dense.map D k) (R.map k)
    (get (.tail _ (.tail _ (.tail _ List.mem_cons_self))))
    (get (.tail _ (.tail _ List.mem_cons_self))) (get (.tail _ List.mem_cons_self))
    ⟨get List.mem_cons_self,small (dep_cut ..)⟩
  exact (done h).imp.imp.imp.imp

theorem Result.arrive (R : Result Γ w u H σ y q z)
    (Z : Region Γ w θ H b M)
    (law : Order.closed n Order.Change.law ∈ Γ) (low : Order.closed n LowTag.law ∈ Γ)
    (O : Force.Preorder Γ w) (D : Dense Γ w y) (qt : Pf Γ (edge w q t) 512) :
    Pf Γ (predense w u θ H t y) (2^248) := by
  have k := comp (Order.Compose.up Γ) (comp (Order.Compose.up _) (Order.Compose.up _))
  have a := asRow (Z.map k) (carryLaw k law) (DecoderArithmetic.Values.closedMap k low)
    (O.map k) (Dense.map D k) (R.map k) 2 1 0
  have b : Goal Γ (rows w q y u θ H) (2^248-2^240+20) := a.all.all.all
  have c : Goal Γ (predense w u θ H t y) (2^248) := by
    unfold predense
    refine Goal.witness (d:=2^248-12) q ?_
    simp only [Line.rename_and,rowsMap]
    exact ((done R.vq).leftRight ((done qt).leftRight b)).raise (by decide)
  exact c (small (predenseSize ..))

end Q5Bounds.Frontend.SetProof.Search.Reflection.Operation.Forward.Joint.Lookup.Listing.Power.Recode.Common
end
