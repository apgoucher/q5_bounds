import Q5Bounds.Q5.Lower.Frontend.CodeFoundationSchema

/-! # The predicate for forced transitivity, with middle operand fixed -/
noncomputable section
namespace Q5Bounds.Frontend.SetProof.Foundation
open Q5Bounds.Q5.Lower
open LaverWA0 VonNeumannArithmetic
open CodeInduction CodeInduction.ForcedFinish
open Q5Bounds.Choice.SetForcing
open SetArithmetic (rename two)
open GraphKit (depth depth_rename depth_and)
open Force (Pf K T B Site valid named edge tr N Laws ap pad get carry carryTr carryValid carryEdge comp)
open Atoms.EqLogic (eqAt memAt renEq renMem carryEq carryActive Expansion)
open Line.Ground (beforeF progressiveF inductionF invariantF)
variable {r n m d e : Nat} {Γ : List (HF.Formula n)} {Δ : List (HF.Formula m)}
  {w : Site n} {f : Fin n → Fin m} {σ : Fin r → Fin n} {φ : HF.Formula (r+1)}
  {x y p q z b s : Fin n}

namespace AtomicInduction
open Atoms.EqLogic (included introLower introChild liftLower lower selectChild liftChild
  carryIncl eqDepth atLower inclDepth keep)
open Atoms.Mem (link linkDepth cap bind found introMem moveFound)
variable {j u t v : Fin n}

def transitiveAt (w : Site n) (p x y z : Fin n) :=
  (valid w p).imp ((eqAt w p x y).imp ((eqAt w p y z).imp (eqAt w p x z)))

def transitiveAll (w : Site n) (y : Fin n) :=
  let w' := ((w.map Fin.succ).map Fin.succ).map Fin.succ
  HF.Formula.all (.all (.all (transitiveAt w' 2 1 y.succ.succ.succ 0)))

theorem renTransitiveAt (f : Fin n → Fin m) :
    rename f (transitiveAt w p x y z) =
      transitiveAt (w.map f) (f p) (f x) (f y) (f z) := by
  simp only [transitiveAt,rename,renEq]
  rfl

theorem transitiveDepth (w : Site n) (p x y z : Fin n) :
    depth (transitiveAt w p x y z) ≤ 89 := by
  have a := eqDepth w p x y
  have b := eqDepth w p y z
  have c := eqDepth w p x z
  simp only [transitiveAt,depth,valid]
  omega

def transitiveTest : Predicate where
  test := transitiveAll
  move f w y := by rw [transitiveAll,rename,rename,rename,renTransitiveAt]; rfl
  small w y := by
    have d := transitiveDepth (((w.map Fin.succ).map Fin.succ).map Fin.succ)
      2 1 y.succ.succ.succ 0
    simp only [transitiveAll,depth]
    omega

theorem specializeTrans (h : Pf Γ (transitiveTest.test w y) d) (p x z : Fin n) :
    Pf Γ (transitiveAt w p x y z) (d+6) := by
  have one := (h.allE p).enlarge
    (max_le le_rfl (cap (transitiveTest.small w y) (by decide))) le_rfl
  rw [rename,rename,renTransitiveAt] at one
  have u := transitiveDepth ((w.map Fin.succ).map Fin.succ) p.succ.succ 1 y.succ.succ 0
  have two := (one.allE x).enlarge
    (max_le le_rfl (cap (Nat.succ_le_succ (Nat.succ_le_succ u)) (by decide))) le_rfl
  rw [rename,renTransitiveAt] at two
  have v := transitiveDepth (w.map Fin.succ) p.succ x.succ y.succ 0
  have three := (two.allE z).enlarge
    (max_le le_rfl (cap (Nat.succ_le_succ v) (by decide))) le_rfl
  rw [renTransitiveAt] at three
  exact three

theorem lowerTrans (o : Force.Preorder Γ w) (e : Expansion Γ w)
    (ih : Pf Γ (childIH transitiveTest w y) 512)
    (vu : Pf Γ (valid w u) 512) (vv : Pf Γ (valid w v) 512)
    (vu' : Pf Γ (edge w v u) 512)
    (a : Pf Γ (Atoms.EqLogic.active w u j y) 512)
    (left : Pf Γ (eqAt w u b j) 512) (right : Pf Γ (eqAt w v j z) 512) :
    Pf Γ (eqAt w v b z) (2^242+6) := by
  have t := specializeTrans (atChild ih a) v b z
  have h := Atoms.EqLogic.persist o e u v b j
  have l := ap (ap (ap (ap h vu) vv) vu') left
  exact pad (ap (ap (ap t vv) l) right) (by decide)

theorem lowerFound (o : Force.Preorder Γ w) (e : Expansion Γ w)
    (ih : Pf Γ (childIH transitiveTest w y) 512)
    (vs : Pf Γ (valid w s) 512) (vu : Pf Γ (valid w u) 512)
    (us : Pf Γ (edge w u s) 512) (a : Pf Γ (Atoms.EqLogic.active w u j y) 512)
    (left : Pf Γ (eqAt w u b j) 512)
    (m : Pf Γ (memAt w u j z) (Atoms.EqLogic.H+7))
    (no : Pf Γ ((found w s b z).imp .bot) 512) : Pf Γ .bot (2^242+300) := by
  have self := ap (o.refl u) vu
  apply pad (witness (k:=2^242+100) m (pad vu (by decide)) self ?_) (by decide)
  intro n' Δ f i v k vv vu' act eq
  have link' := Atoms.EqLogic.transAt (o.map i) (carryValid i vs) (carryValid i vu) vv
    vu' (carryEdge i us)
  have both := lowerTrans (o.map i) (e.map i) (carryIH i ih) (carryValid i vu) vv vu'
    (carryActive i a) (carryEq i left) eq
  have h := putFound vv link' (putHit act both)
  exact pad (ap (denyFound i no) h) (by decide)

theorem transWitness (o : Force.Preorder Γ w) (e : Expansion Γ w)
    (ih : Pf Γ (childIH transitiveTest w y) 512)
    (vp : Pf Γ (valid w p) 512) (vq : Pf Γ (valid w q) 512)
    (vs : Pf Γ (valid w s) 512)
    (qp : Pf Γ (edge w q p) 512) (sq : Pf Γ (edge w s q) 512)
    (m : Pf Γ (memAt w q b y) (Atoms.EqLogic.H+7))
    (inc : Pf Γ (included w p y z) Atoms.EqLogic.H)
    (no : Pf Γ ((found w s b z).imp .bot) 512) : Pf Γ .bot (2^242+460) := by
  have sp := ap (ap (ap (ap (ap (o.trans p q s) vp) vq) vs) sq) qp
  apply pad (witness (k:=2^242+300) m vs sq ?_) (by decide)
  intro n' Δ f i u j vu us a h
  have up := ap (ap (ap (ap (ap ((o.map i).trans (f p) (f s) u)
    (carryValid i vp)) (carryValid i vs)) vu) us) (carryEdge i sp)
  have mb := Atoms.EqLogic.atChild (atLower (carryIncl i inc) vu (pad up (by decide)))
    (pad a (by decide))
  exact lowerFound (o.map i) (e.map i) (carryIH i ih) (carryValid i vs) vu us a h mb
    (denyFound i no)

set_option maxHeartbeats 800000 in
theorem transFound (o : Force.Preorder Γ w) (e : Expansion Γ w)
    (ih : Pf Γ (childIH transitiveTest w y) 512)
    (vp : Pf Γ (valid w p) 512) (vq : Pf Γ (valid w q) 512)
    (vs : Pf Γ (valid w s) 512)
    (qp : Pf Γ (edge w q p) 512) (sq : Pf Γ (edge w s q) 512)
    (m : Pf Γ (memAt w q b y) (Atoms.EqLogic.H+7))
    (inc : Pf Γ (included w p y z) Atoms.EqLogic.H) :
    Pf Γ (found w s b z) (2^242+470) := by
  let Δ := (found w s b z).imp .bot :: Γ
  have i : Force.extend id Γ Δ := keep (fun _ h => .tail _ h)
  have o' : Force.Preorder Δ w := o.map i
  have e' : Expansion Δ w := e.map i
  have l : ∀ u ∈ Γ, u ∈ Δ := fun _ h => .tail _ h
  have bad := transWitness o' e' (ih.weaken l) (vp.weaken l) (vq.weaken l)
    (vs.weaken l) (qp.weaken l) (sq.weaken l) (m.weaken l) (inc.weaken l)
    (get List.mem_cons_self)
  apply bad.impI.classical.enlarge _ (by decide)
  have d := Atoms.Mem.foundDepth w s b z
  simp only [price,depth,K]
  omega

set_option maxHeartbeats 650000 in
theorem transMember (o : Force.Preorder Γ w) (e : Expansion Γ w)
    (ih : Pf Γ (childIH transitiveTest w y) 512)
    (vp : Pf Γ (valid w p) 512) (vq : Pf Γ (valid w q) 512)
    (qp : Pf Γ (edge w q p) 512) (act : Pf Γ (Atoms.EqLogic.active w q b x) 512)
    (left : Pf Γ (included w p x y) Atoms.EqLogic.H)
    (right : Pf Γ (included w p y z) Atoms.EqLogic.H) :
    Pf Γ (memAt w q b z) (2^242+476) := by
  have m := Atoms.EqLogic.atChild (atLower left vq (pad qp (by decide))) (pad act (by decide))
  let Δ := link (w.map Fin.succ) 0 q.succ :: Γ.map (rename Fin.succ)
  have i : Force.extend Fin.succ Γ Δ := bind
  have l : Pf Δ (link (w.map Fin.succ) 0 q.succ) 0 := get List.mem_cons_self
  have r := cap (linkDepth (w.map Fin.succ) 0 q.succ) (by decide)
  have f := transFound (s:=0) (o.map i) (e.map i) (carryIH i ih)
    (carryValid i vp) (carryValid i vq) (pad (l.left r) (by decide)) (carryEdge i qp)
    (pad (l.right r) (by decide)) (carryMem i m) (carryIncl i right)
  exact introMem f

theorem transInclusion (o : Force.Preorder Γ w) (e : Expansion Γ w)
    (ih : Pf Γ (childIH transitiveTest w y) 512) (vp : Pf Γ (valid w p) 512)
    (left : Pf Γ (included w p x y) Atoms.EqLogic.H)
    (right : Pf Γ (included w p y z) Atoms.EqLogic.H) :
    Pf Γ (included w p x z) (2^242+490) := by
  let w' := w.map Fin.succ
  let Δ := lower Γ w p
  have i := liftLower Γ w p
  have j := liftChild Δ w' 0 x.succ
  have k := comp i j
  have vq : Pf Δ (valid w' 0) 512 := get (.tail _ List.mem_cons_self)
  have qp : Pf Δ (edge w' 0 p.succ) 512 := get List.mem_cons_self
  have act : Pf (selectChild Δ w' 0 x.succ)
      (Atoms.EqLogic.active (w'.map Fin.succ) (Fin.succ 0) 0 x.succ.succ) 512 :=
    get List.mem_cons_self
  have v' := carryValid j vq
  have l' := carryEdge j qp
  have m := transMember (o.map k) (e.map k) (carryIH k ih)
    (carryValid k vp) v' l' act (carryIncl k left) (carryIncl k right)
  have body := introChild (Γ:=Δ) (w:=w') (q:=0) (x:=x.succ) (y:=z.succ) m
  exact introLower (Γ:=Γ) (w:=w) (p:=p) (x:=x) (y:=z) body

end AtomicInduction

end Q5Bounds.Frontend.SetProof.Foundation
end
