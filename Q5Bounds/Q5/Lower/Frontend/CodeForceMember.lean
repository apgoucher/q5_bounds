import Q5Bounds.Q5.Lower.Frontend.CodeForceHit

/-! # Two-place congruence for forced membership at the Foundation site

Membership at a condition is witnessed densely by an active child. In
the second use of density the original member and its representative
may already have different names. -/
noncomputable section
namespace Q5Bounds.Frontend.SetProof.Foundation
open Q5Bounds.Q5.Lower
open LaverWA0 VonNeumannArithmetic
open Force (Pf K T Site valid edge ap pad get carry carryValid carryEdge)
open Atoms.Mem (link hit found cap cheap foundDepth linkDepth sampleDepth moveLink moveFound moveHit)
open private CodeInduction.Line.rename_and from Q5Bounds.Q5.Lower.Frontend.CodeLineTheory
open SetArithmetic (rename two)
open GraphKit (depth depth_and depth_ex)
open Atoms.EqLogic
variable {n m r d e h : Nat} {Γ : List (HF.Formula n)} {Δ : List (HF.Formula m)}
    {w : Site n} {p q x y z t s b l : Fin n} {f : Fin n → Fin m}
    {σ τ : Fin r → Fin n} {u : HF.Formula r}

variable {r₀ : Fin n}

private theorem contradict (a : Data Γ w) (vp : Pf Γ (valid w p) 512)
    (vq : Pf Γ (valid w q) 512) (vr : Pf Γ (valid w r₀) 512) (vs : Pf Γ (valid w s) 512)
    (qp : Pf Γ (edge w q p) 512) (rq : Pf Γ (edge w r₀ q) 512) (sr : Pf Γ (edge w s r₀) 512)
    (xy : Pf Γ (eqAt w p x y) 512) (xb : Pf Γ (eqAt w r₀ x b) 512)
    (bl : Pf Γ (eqAt w s b l) 512) (act : Pf Γ (Atoms.EqLogic.active w s l t) 512)
    (no : Pf Γ ((found w q y t).imp .bot) 512) : Pf Γ .bot (T+256) := by
  have b₀ : 512 ≤ T := by decide
  have sq := chain a (pad vq b₀) (pad vr b₀) (pad vs b₀) sr rq
  have sp := chain a (pad vp b₀) (pad vq b₀) (pad vs b₀) sq qp
  have yx := a.lowerEq vp vs sp (a.symmetry vp xy)
  have xl := combineEq a vs (descendEq a vr vs sr xb) bl
  have yl := ap (ap (ap (a.here.trans s y x l) vs) yx) xl
  exact pad (ap no (putFound vs sq (putHit act yl))) (by omega)

private theorem secondMemberWitness (a : Data Γ w) (vp : Pf Γ (valid w p) 512)
    (vq : Pf Γ (valid w q) 512) (vr : Pf Γ (valid w r₀) 512)
    (qp : Pf Γ (edge w q p) 512) (rq : Pf Γ (edge w r₀ q) 512)
    (xy : Pf Γ (eqAt w p x y) 512) (zt : Pf Γ (eqAt w p z t) 512)
    (act : Pf Γ (Atoms.EqLogic.active w r₀ b z) 512) (xb : Pf Γ (eqAt w r₀ x b) 512)
    (no : Pf Γ ((found w q y t).imp .bot) 512) : Pf Γ .bot (T+448) := by
  have c : 512 ≤ T := by decide
  have rp := chain a (pad vp c) (pad vq c) (pad vr c) rq qp
  have bt := includeChild a vp vr rp zt act
  have step := Force.self a.order (pad vr c)
  apply pad (witness (k:=T+256) bt (pad vr (by omega)) step ?_) (by omega)
  intro m Δ f i s l vs sr lt bl
  exact contradict (a.map i) (carryValid i vp) (carryValid i vq) (carryValid i vr) vs
    (carryEdge i qp) (carryEdge i rq) sr (carryEq i xy) (carryEq i xb) bl lt (denyFound i no)

private theorem firstMemberWitness (a : Data Γ w) (vp : Pf Γ (valid w p) 512)
    (vq : Pf Γ (valid w q) 512) (qp : Pf Γ (edge w q p) 512)
    (xy : Pf Γ (eqAt w p x y) 512) (zt : Pf Γ (eqAt w p z t) 512)
    (xz : Pf Γ (memAt w p x z) 512)
    (no : Pf Γ ((found w q y t).imp .bot) 512) : Pf Γ .bot (T+608) := by
  apply pad (witness (k:=T+448) xz vq qp ?_) (by unfold T; omega)
  intro m Δ f i r₀ b vr rq act xb
  exact secondMemberWitness (a.map i) (carryValid i vp) (carryValid i vq) vr
    (carryEdge i qp) rq (carryEq i xy) (carryEq i zt) act xb (denyFound i no)

private theorem meet (a : Data Γ w) (vp : Pf Γ (valid w p) 512)
    (vq : Pf Γ (valid w q) 512) (qp : Pf Γ (edge w q p) 512)
    (xy : Pf Γ (eqAt w p x y) 512) (zt : Pf Γ (eqAt w p z t) 512)
    (xz : Pf Γ (memAt w p x z) 512) : Pf Γ (found w q y t) (T+624) := by
  have i := Force.addContext Γ ((found w q y t).imp .bot)
  have h := firstMemberWitness (a.map i) (carryValid i vp) (carryValid i vq) (carryEdge i qp)
    (carryEq i xy) (carryEq i zt) (carryMem i xz) (get List.mem_cons_self)
  apply h.impI.classical.enlarge _ (by omega)
  have b := foundDepth w q y t
  simp only [price,depth,K]
  omega

theorem Data.member (a : Data Γ w) (vp : Pf Γ (valid w p) 512)
    (xy : Pf Γ (eqAt w p x y) 512) (zt : Pf Γ (eqAt w p z t) 512)
    (xz : Pf Γ (memAt w p x z) 512) : Pf Γ (memAt w p y t) (T+630) := by
  let l := link (w.map Fin.succ) 0 p.succ
  have i := Atoms.Mem.bind (Γ:=Γ) (a:=l)
  have b : Pf (l :: Γ.map (rename Fin.succ)) l 0 := get List.mem_cons_self
  have c := cap (linkDepth (w.map Fin.succ) 0 p.succ) (by decide)
  have u := meet (a.map i) (carryValid i vp) (pad (b.left c) (by decide))
    (pad (b.right c) (by decide)) (carryEq i xy) (carryEq i zt) (carryMem i xz)
  exact Atoms.Mem.introMem u

end Q5Bounds.Frontend.SetProof.Foundation
end
