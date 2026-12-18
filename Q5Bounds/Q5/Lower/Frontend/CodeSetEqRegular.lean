import Q5Bounds.Q5.Lower.Frontend.CodeSetEqDeny

/-! # Double-negated equality gives both inclusions -/
noncomputable section
namespace Q5Bounds.Frontend.SetProof.Atoms
open Q5Bounds.Q5.Lower
open LaverWA0 VonNeumannArithmetic
open Q5Bounds.Choice.SetForcing
open CodeInduction Force
open SetArithmetic (rename two)
open GraphKit (depth depth_and)
open private Line.rename_and from Q5Bounds.Q5.Lower.Frontend.CodeLineTheory
open private extension from Q5Bounds.Q5.Lower.Frontend.CodeSetAtoms

variable {n m d e : Nat} {Γ : List (HF.Formula n)} {Δ : List (HF.Formula m)}
    {w : Site n} {p q x y z : Fin n} {f : Fin n → Fin m}

namespace EqLogic

variable {a b : Fin n}

def denseEq (w : Site n) (p x y : Fin n) :=
  tr w p (two x y) (N (N (.eq 0 1)))

theorem carryDense (i : Force.extend f Γ Δ) (h : Pf Γ (denseEq w p x y) 512) :
    Pf Δ (denseEq (w.map f) (f p) (f x) (f y)) 512 :=
  carryTwo i h

/-- A fresh condition forcing non-membership would force inequality,
contradicting double-negated equality at the original condition. -/
theorem denseChild (o : Force.Preorder Γ w) (law : Expansion Γ w)
    (side : Side x y a b) (vp : Pf Γ (valid w p) 512) (vq : Pf Γ (valid w q) 512)
    (qp : Pf Γ (edge w q p) 512) (act : Pf Γ (active w q z a) 512)
    (nn : Pf Γ (denseEq w p x y) 512) :
    Pf Γ (tr w q (two z b) (N (N (.mem 0 1)))) (H+37) := by
  let Λ := below Γ w q (two z b) (N (.mem 0 1))
  have i := intoBelow Γ w q (two z b) (N (.mem 0 1))
  have r : Pf Λ (valid (w.map Fin.succ) 0) 512 := get (.tail _ (.tail _ List.mem_cons_self))
  have rq : Pf Λ (edge (w.map Fin.succ) 0 q.succ) 512 := get (.tail _ List.mem_cons_self)
  have no : Pf Λ (tr (w.map Fin.succ) 0 (two z.succ b.succ) (N (.mem 0 1))) 512 := by
    rw [← SetArithmetic.two_map Fin.succ]
    exact get List.mem_cons_self
  have link := transAt (o.map i) (carryValid i vp) (carryValid i vq) r rq (carryEdge i qp)
  have deny := denyEq (o.map i) (law.map i) (side.map Fin.succ)
    (carryValid i vq) r rq (carryActive i act) no
  have bad := Force.mp (a:=N (.eq 0 1)) (b:=.bot) (by decide)
    (carryDense i nn) (pad r (by decide : 512 ≤ H+22)) (pad link (by decide)) deny
  exact Force.impI (a:=N (.mem 0 1)) (b:=.bot) (σ:=two z b) (w:=w) (p:=q) (Γ:=Γ)
    (by decide) bad

theorem regularChildren (o : Force.Preorder Γ w) (law : Expansion Γ w) (mem : MemberLaw Γ w)
    (side : Side x y a b) (vp : Pf Γ (valid w p) 512) (vq : Pf Γ (valid w q) 512)
    (qp : Pf Γ (edge w q p) 512) (nn : Pf Γ (denseEq w p x y) 512) :
    Pf Γ (children w q a b) (H+44) := by
  have i := liftChild Γ w q a
  have act : Pf (selectChild Γ w q a) (active (w.map Fin.succ) q.succ 0 a.succ) 512 :=
    get List.mem_cons_self
  have h := denseChild (o.map i) (law.map i) (side.map Fin.succ)
    (carryValid i vp) (carryValid i vq) (carryEdge i qp) act (carryDense i nn)
  have reg := (mem.map i).regular q.succ 0 b.succ
  exact introChild (ap (ap reg (carryValid i vq)) h)

theorem regularIncl (o : Force.Preorder Γ w) (law : Expansion Γ w) (mem : MemberLaw Γ w)
    (side : Side x y a b) (vp : Pf Γ (valid w p) 512) (nn : Pf Γ (denseEq w p x y) 512) :
    Pf Γ (included w p a b) (2^241) := by
  have i := liftLower Γ w p
  have q : Pf (lower Γ w p) (valid (w.map Fin.succ) 0) 512 :=
    get (.tail _ List.mem_cons_self)
  have qp : Pf (lower Γ w p) (edge (w.map Fin.succ) 0 p.succ) 512 := get List.mem_cons_self
  have h := regularChildren (o.map i) (law.map i) (mem.map i) (side.map Fin.succ)
    (carryValid i vp) q qp (carryDense i nn)
  exact pad (introLower h) (by decide)

open private Line.Ground.depth_bound from Q5Bounds.Q5.Lower.Frontend.CodeLineGround

theorem regular (o : Force.Preorder Γ w) (law : Expansion Γ w) (mem : MemberLaw Γ w)
    (p x y : Fin n) :
    Pf Γ ((valid w p).imp ((denseEq w p x y).imp (eqAt w p x y))) (2^242) := by
  let Δ := denseEq w p x y :: valid w p :: Γ
  have i : Force.extend id Γ Δ := keep fun _ hu => .tail _ (.tail _ hu)
  have o' : Force.Preorder Δ w := o.map i
  have law' : Expansion Δ w := law.map i
  have mem' : MemberLaw Δ w := mem.map i
  have hp : Pf Δ (valid w p) 512 := get (.tail _ List.mem_cons_self)
  have h : Pf Δ (denseEq w p x y) 512 := get List.mem_cons_self
  have g := merge law' hp (regularIncl o' law' mem' (.inl ⟨rfl,rfl⟩) hp h)
    (regularIncl o' law' mem' (.inr ⟨rfl,rfl⟩) hp h)
  apply g.impI.impI.enlarge _ (by decide)
  have a := eqDepth w p x y
  have b : depth (denseEq w p x y) ≤ 94 :=
    Line.Ground.depth_bound (N (N (.eq 0 1 : HF.Formula 2))) p w.carrier w.order w.names (two x y)
  simp only [price,depth,valid,K]
  omega

end EqLogic

theorem eqRegular {Ω : List (HF.Formula 1)}
    (o : Force.Preorder (context Ω) site) (h : EqLaw Ω) (mem : MemberLaw (context Ω) site) :
    Pf (context Ω) (regularity (.eq 0 1)) (2^242) :=
  EqLogic.regular o h.expand mem 0 2 3

end Q5Bounds.Frontend.SetProof.Atoms
end
