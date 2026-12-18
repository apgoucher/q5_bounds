import Q5Bounds.Q5.Lower.Frontend.CodeInitialHistoryPush
import Q5Bounds.Q5.Lower.Frontend.CodeInitialHistoryLifts

/-! # Reflecting equality of two old readings

A counterexample below the old head would force negative equality.
Move this single formula along the two edges and lift that refinement
below the later condition. Equality at the lift gives the contradiction
needed for regularity in the earlier order. -/
set_option pp.maxSteps 1200
noncomputable section
namespace Q5Bounds.Frontend.SetProof.GraphCollect.Assemble.Gap.Early.Index.DC.Exclusion.PathName.Enumeration
open Q5Bounds.Q5 Q5Bounds.Q5.Lower
open LaverWA0 VonNeumannArithmetic
open CodeInduction
open GraphKit (depth depth_rename)
open Force (Site Pf K get pad comp carry checkAt edge)
open HeadForcing.Dependent (History Link)
open Q5Bounds.Choice.SetForcing
open Q5Bounds.Choice (seqFormula)
open Measure.Pinned (registered)
open Source.Forcing.Realize.Critical
variable {n m k d : Nat} {Γ : List (HF.Formula n)} {Δ : List (HF.Formula m)}
    {f : Fin n → Fin m} {w v : Site n} {α : Fin 7 → Fin n}
    {E κ p t η r x C B T C' B' r' x' q y y' a i : Fin n}

open Atoms.EqLogic (eqAt)
open SetArithmetic (two)
open HeadForcing.Dependent.Transition
open GraphKit.Orders (cutF)
open Force (ap carryValid carryEdge)

variable {z : Fin n}

private theorem deny (deny : Pf Γ (Decide.notEq v q x y) (2^246+200))
    (vr : Pf Γ (Force.valid v r) 512) (rq : Pf Γ (edge v r q) (2^245))
    (eq : Pf Γ (eqAt v r x y) (2^248+2^246)) :
    Pf Γ .bot (2^248+2^246+5) := by
  have a := DC.First.applyAt (σ:=two x y) (a:=.eq 0 1) (b:=.bot)
    (p:=q) (q:=r) (C:=v.carrier) (D:=v.order) (d:=2^246+200) (j:=512)
    (k:=2^245) (e:=2^248+2^246) (by decide) deny vr rq eq
  exact a

private theorem installEdge (h : Pf Γ (edge v p q) d)
    (go : ∀ {Δ}, Force.extend id Γ Δ → Pf Δ (edge v p q) (2^245) → Pf Δ .bot k) :
    Pf Γ .bot (max d k + 3) := by
  exact (h.cut (go (Force.addContext Γ (edge v p q)) (get List.mem_cons_self))).enlarge
    (of_decide_eq_true rfl) (by omega)

private theorem joinLater (ramps : Ramps Γ w v κ) (O : Force.Preorder Γ v)
    (vp : Pf Γ (Force.valid w p) 512) (vq : Pf Γ (Force.valid w q) 512)
    (vr : Pf Γ (Force.valid v r) 512) (rq : Pf Γ (edge v r q) (2^245))
    (qp : Pf Γ (edge w q p) 512) : Pf Γ (edge v r p) (2^246+12) :=
  pad (ap (ap (ap (ap (ap (O.trans p q r) (ramps.up vp)) (ramps.up vq)) vr) rq)
    (ramps.edgeUp vq vp (pad qp (by decide)))) (by decide)

theorem Transport.reflect (h : Transport Γ w v E κ) (ramps : Ramps Γ w v κ)
    (cw : Short.Rules Γ w) (cv : Short.Rules Γ v)
    (vz : Pf Γ (Force.valid v z) 512) (va : Pf Γ (Force.valid w a) 512)
    (cut : Pf Γ (cutF z κ a) 512) (vp : Pf Γ (Force.valid w p) 512)
    (pa : Pf Γ (edge w p a) (2^245))
    (ex : Pf Γ (entry E x x') (2^246)) (ey : Pf Γ (entry E y y') (2^246))
    (yes : ∀ {m} {Δ : List (HF.Formula m)} {f : Fin n → Fin m}, Force.extend f Γ Δ →
      ∀ r, Pf Δ (Force.valid (v.map f) r) 512 → Pf Δ (edge (v.map f) r (f z)) (2^245) →
      Pf Δ (edge (v.map f) r (f p)) (2^245) →
      Pf Δ (eqAt (v.map f) r (f x') (f y')) (2^248+2^246)) :
    Pf Γ (eqAt w p x y) (2^248+2^246+2^245) := by
  refine pad (Decide.regular (d:=2^248+2^246+2^244) (σ:=two x y)
    cw.A vp (.eq 0 1) (by decide) ?_) (by decide)
  intro m Δ f i q vq qp no
  rw [SetArithmetic.two_map] at no
  have denial : Pf Δ (Decide.notEq (v.map f) q (f x') (f y')) (2^246+200) :=
    (h.map i).notEqual vq (carry i ex) (carry i ey) (pad no (by decide))
  have qa := DC.First.chainJoin (w:=w.map f) (p:=f a) (q:=f p) (u:=q)
    (a:=512) (b:=2^245) (cw.O.map i) (carryValid i va) (carryValid i vp) vq qp (carryEdge i pa)
  refine pad (installEdge (v:=w.map f) (p:=q) (q:=f a) (k:=2^248+2^246+2^243+80) qa ?_) (by decide)
  intro Ξ j qa'
  have ij := comp i j
  have ca := carry ij cut
  rw [Order.Compose.renCut] at ca
  have vq' := carryValid j vq
  refine pad ((ramps.map ij).lift (d:=2^248+2^246+60) (h:=q) (z:=f z) (a:=f a)
    (carryValid ij vz) (carryValid ij va) ca vq' qa' ?_) (by decide)
  intro l Θ g k r vr rz rq
  have ik := comp ij k
  have jk := comp j k
  have hi := carryValid jk vq
  have e := carryEdge jk qp
  have rp := joinLater (p:=g (f p)) (q:=g q) (r:=r) (ramps.map ik)
    (cv.O.map ik) (carryValid ik vp) hi vr rq e
  refine pad (installEdge (k:=2^248+2^246+5) rp ?_) (by decide)
  intro Ψ b rp'
  have t := comp ik b
  have u := comp jk b
  have vr' := carryValid b vr
  have rz' := carryEdge b rz
  have rq' := carryEdge b rq
  have eq := yes t r vr' rz' rp'
  have ng := Decide.carryNotEq u denial
  exact deny ng vr' rq' eq

end Q5Bounds.Frontend.SetProof.GraphCollect.Assemble.Gap.Early.Index.DC.Exclusion.PathName.Enumeration
end
