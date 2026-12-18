import Q5Bounds.Q5.Lower.Frontend.CodeSitePowerCommonPositive
import Q5Bounds.Q5.Lower.Frontend.ForcingMeasurePinBase

/-! # A single ground statement for the two simultaneous decision problems

Below t, choose q before the row j and refinement r. At the projection
p of r, a hit consists of a low extension a, a deciding condition s
and a witness of compatibility of r with a. Every common extension of
q and a lies below s.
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

open GraphKit.Orders (cutF dep_cut)
open Measure.Pinned (joint)
open private Line.rename_and Line.rename_ex
  from Q5Bounds.Q5.Lower.Frontend.CodeLineTheory
open private Union.opening from Q5Bounds.Q5.Lower.Frontend.CodeSiteRankUnionStageCutoff

def details (w : Site n) (q y H j r p a s : Fin n) : HF.Formula n :=
  andF (andF (.mem a H) (Force.valid w a))
    (andF (andF (edge w a p) (Force.valid w s))
      (andF (settled w j y s) (andF (covers w q a s) (joint w r a))))

def response (w : Site n) (q y H j r p : Fin n) : HF.Formula n :=
  ex (ex (details ((w.map Fin.succ).map Fin.succ)
    q.succ.succ y.succ.succ H.succ.succ j.succ.succ r.succ.succ p.succ.succ 1 0))

def meets (w : Site n) (q y u θ H : Fin n) : HF.Formula n :=
  let W := ((w.map Fin.succ).map Fin.succ).map Fin.succ
  .all (.all (.all ((Force.valid W 2).imp ((edge W 2 q.succ.succ.succ).imp
    ((HF.Formula.mem 1 u.succ.succ.succ).imp ((cutF 2 θ.succ.succ.succ 0).imp
      (response W q.succ.succ.succ y.succ.succ.succ H.succ.succ.succ 1 2 0)))))))

def claim (w : Site n) (u θ H t y : Fin n) : HF.Formula n :=
  let W := w.map Fin.succ
  ex (andF (Force.valid W 0) (andF (edge W 0 t.succ)
    (meets W 0 y.succ u.succ θ.succ H.succ)))

theorem detailsMap (f : Fin n → Fin m) :
    rename f (details w q y H j r p a s) =
      details (w.map f) (f q) (f y) (f H) (f j) (f r) (f p) (f a) (f s) := by
  simp only [details,Line.rename_and,settledMap,coversMap]
  rfl

theorem responseMap (f : Fin n → Fin m) :
    rename f (response w q y H j r p) =
      response (w.map f) (f q) (f y) (f H) (f j) (f r) (f p) := by
  simp only [response,Line.rename_ex,detailsMap]
  rfl

theorem meetsMap (f : Fin n → Fin m) :
    rename f (meets w q y u θ H) = meets (w.map f) (f q) (f y) (f u) (f θ) (f H) := by
  simp only [meets,rename,Order.Compose.renCut,responseMap]
  rfl

theorem claimMap (f : Fin n → Fin m) :
    rename f (claim w u θ H t y) = claim (w.map f) (f u) (f θ) (f H) (f t) (f y) := by
  simp only [claim,Line.rename_ex,Line.rename_and,meetsMap]
  rfl

theorem detailsSize (w : Site n) (q y H j r p a s : Fin n) :
    depth (details w q y H j r p a s) ≤ 140 := by
  have o := settledSize w j y s
  have c := coversSize w q a s
  have joint' : depth (joint w r a) ≤ 90 := of_decide_eq_true rfl
  simp only [details,depth_and,Force.valid,Atoms.EqLogic.edgeDepth,depth]
  omega

theorem responseSize (w : Site n) (q y H j r p : Fin n) :
    depth (response w q y H j r p) ≤ 150 := by
  rw [response,depth_ex,depth_ex]
  exact (Nat.add_le_add_right (Nat.add_le_add_right (detailsSize ..) 3) 3).trans (by decide)

theorem meetsSize (w : Site n) (q y u θ H : Fin n) : depth (meets w q y u θ H) ≤ 160 := by
  have c := dep_cut 2 θ.succ.succ.succ 0
  have r := responseSize (((w.map Fin.succ).map Fin.succ).map Fin.succ)
    q.succ.succ.succ y.succ.succ.succ H.succ.succ.succ 1 2 0
  simp only [meets,depth,Force.valid,Atoms.EqLogic.edgeDepth]
  omega

theorem claimSize (w : Site n) (u θ H t y : Fin n) : depth (claim w u θ H t y) ≤ 180 := by
  have h := meetsSize (w.map Fin.succ) 0 y.succ u.succ θ.succ H.succ
  simp only [claim,depth_ex,depth_and,depth,Force.valid,Atoms.EqLogic.edgeDepth]
  omega

theorem ask (h : Pf Γ (meets w q y u θ H) 512)
    (vr : Pf Γ (Force.valid w r) 512) (rq : Pf Γ (edge w r q) (2^245))
    (hj : Pf Γ (.mem j u) 24) (cut : Pf Γ (cutF r θ p) 24) :
    Hit Γ (response w q y H j r p) (2^245+3) := by
  have g := Hit.mk h ((meetsSize ..).trans (by decide))
  unfold meets at g
  have a := g.atSlot r
  rw [rename] at a
  have b := a.atSlot j
  rw [rename,rename] at b
  have v := b.atSlot p
  simp only [rename,Order.Compose.renCut,responseMap] at v
  have k : Hit Γ ((Force.valid w r).imp ((edge w r q).imp ((HF.Formula.mem j u).imp
      ((cutF r θ p).imp (response w q y H j r p))))) 518 := v
  exact (((k.ap vr).ap rq).ap hj).ap cut

theorem openResponse (h : Hit Γ (response w q y H j r p) e)
    (go : ∀ {m} {Δ : List (HF.Formula m)} {f : Fin n → Fin m}, Force.extend f Γ Δ →
      ∀ a s v, Pf Δ (.mem a (f H)) 48 → Pf Δ (Force.valid (w.map f) a) 512 →
      Pf Δ (edge (w.map f) a (f p)) 512 → Pf Δ (Force.valid (w.map f) s) 512 →
      Pf Δ (settled (w.map f) (f j) (f y) s) 512 → Pf Δ (covers (w.map f) (f q) a s) 512 →
      Pf Δ (Force.valid (w.map f) v) 512 → Pf Δ (edge (w.map f) v (f r)) 512 →
      Pf Δ (edge (w.map f) v a) 512 → Pf Δ .bot d) :
    Pf Γ .bot (max e d+240) := by
  unfold response at h
  have k := h.opened.opened
  have i := comp (Union.opening h) (Union.opening h.opened)
  unfold details at k
  have l := k.right.right.right.right
  unfold joint at l
  have m := Union.opening l
  have g := l.opened
  unfold Measure.Pinned.together at g
  have decided := carry m k.right.right.left.pf
  have guarantee := carry m k.right.right.right.left.pf
  rw [settledMap] at decided
  rw [coversMap] at guarantee
  have z := go (comp i m) (Fin.succ 1) (Fin.succ 0) 0 (carry m k.left.left.pf)
    (pad (carryValid m k.left.right.pf) (by decide))
    (pad (carryEdge m k.right.left.left.pf) (by decide))
    (pad (carryValid m k.right.left.right.pf) (by decide))
    (pad decided (by decide)) (pad guarantee (by decide))
    (pad g.left.pf (by decide)) (pad g.right.left.pf (by decide)) (pad g.right.right.pf (by decide))
  have t := l.elim (p:=.bot) (e:=d) (done z) (of_decide_eq_true rfl)
  have b := h.opened.elim (p:=.bot) (e:=max 96 d+48) (done t) (of_decide_eq_true rfl)
  exact pad (h.elim (p:=.bot) (e:=max 0 (max 96 d+48)+48) (done b)
    (of_decide_eq_true rfl)) (by omega)

end Q5Bounds.Frontend.SetProof.Search.Reflection.Operation.Forward.Joint.Lookup.Listing.Power.Recode.Common
end
