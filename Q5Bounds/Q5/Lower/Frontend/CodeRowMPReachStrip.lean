import Q5Bounds.Q5.Lower.Frontend.CodeRowMPReachStripOrder
import Q5Bounds.Q5.Lower.Frontend.CodeRowMPReachDiv
import Q5Bounds.Q5.Lower.Frontend.CodeRowMPTagSum

/-! # Divisibility of the remaining summand

With x + y = z and D u = x, D r = z, positivity gives u ≤ r.
Choose k with u + k = r (zero in case of equality). Distribute
on the right and cancel x to deduce D k = y in the row context.
-/

noncomputable section
namespace Q5Bounds.Frontend.SetProof.Row.MP.Witness.Reach.Pure
open Q5Bounds.Q5.Lower
open LaverWA0 VonNeumannArithmetic
open CodeInduction DecoderArithmetic
open AddSeed (Pf get extra pad)
open Source.Forcing.Arithmetic (prodF)
open Unpair (plusMap plusNumber splitAt)
variable {n : Nat} {Γ : List (HF.Formula n)}
  {x y z D o u r k t : Fin n}

private theorem distRight (A : Base Γ) (v : Pf Γ (plus u k r) 24)
    (l : Pf Γ (prodF D u x) 0) (b : Pf Γ (prodF D k t) 24)
    (h : Pf Γ (prodF D r z) 0) : Pf Γ (plus x t z) (2^227) := by
  have F := A.facts
  have nd := Ring.input l
  have s : Pf Γ (plus u k r) 48 := pad v (by decide)
  have gs := Difference.guards s
  have l' := Commutative.mul F.data F.compare F.left F.addInd F.ind nd gs.1 (pad l (by decide))
  have b' := Commutative.mul F.data F.compare F.left F.addInd F.ind nd gs.2 (pad b (by decide))
  have h' := Commutative.mul F.data F.compare F.left F.addInd F.ind nd
    (pad (plusNumber v) (by decide)) (pad h (by decide))
  let P := prodF u D x
  let Q := prodF k D t
  let R := prodF r D z
  have j := Force.comp (Force.addContext Γ P)
    (Force.comp (Force.addContext (P :: Γ) Q) (Force.addContext (Q :: P :: Γ) R))
  have w := dist (i:=D) (p:=x) (q:=t) (w:=z) (A.map j) (extra R (extra Q (extra P s)))
    (get (.tail _ (.tail _ List.mem_cons_self))) (get (.tail _ List.mem_cons_self))
    (get List.mem_cons_self)
  have q := (w.inlineProof (extra Q (extra P h'))).inlineProof (extra P b')
  exact pad (q.inlineProof l') (by decide)

private theorem stripProduct (A : Base Γ) (s : Pf Γ (plus x y z) 0)
    (v : Pf Γ (plus u k r) 24) (l : Pf Γ (prodF D u x) 0)
    (b : Pf Γ (prodF D k t) 24) (h : Pf Γ (prodF D r z) 0) :
    Pf Γ (prodF D k y) (2^227+700000) := by
  let P := plus x t z
  have B := A.map (Force.addContext Γ P)
  have eq := Tag.Sum.cancel (i:=t) ⟨B.facts,Grow.laws B⟩
    (get List.mem_cons_self) (extra P (pad s (by decide)))
  let Q := HF.Formula.eq t y
  have g := Unpair.LeftProof.moveProduct (u:=y) (A.facts.data.basis.env.push Q)
    (get List.mem_cons_self) (extra Q (pad b (by decide)))
  exact pad (g.inlineProof (eq.inlineProof (distRight A v l b h))) (by decide)

private theorem stripAt (A : Base Γ) (s : Pf Γ (plus x y z) 0)
    (l : Pf Γ (prodF D u x) 0) (h : Pf Γ (prodF D r z) 0)
    (v : Pf Γ (plus u k r) 24) : Pf Γ (Div D y) (2^227+800000) := by
  have nk := (Difference.guards (pad v (by decide))).2
  refine pad (Values.pick (p:=Div D y) (e:=2^227+750000) Values.mulSize
    (A.facts.data.mulAt (Ring.input l) nk) ((divSizeSmall ..).trans (by decide)) ?_) (by decide)
  intro m Δ f i t _ body
  rw [divRename]
  have b : Pf Δ (prodF (f D) (f k) t) 24 := body
  exact pad (divIntro (Values.num i nk) (stripProduct (A.map i) (plusMap i s)
    (plusMap i v) (Unpair.prodMap i l) b (Unpair.prodMap i h))) (by decide)

private theorem stripEq (A : Base Γ) (s : Pf Γ (plus x y z) 0)
    (nu : Pf Γ (number u) 0) (l : Pf Γ (prodF D u x) 0)
    (h : Pf Γ (prodF D r z) 0) (eq : Pf Γ (.eq r u) 0) :
    Pf Γ (Div D y) (2^227+900000) := by
  refine pad (Values.pickZero (p:=Div D y) (e:=2^227+870000) A.facts.data
    ((divSizeSmall ..).trans (by decide)) ?_) (by decide)
  intro m Δ f i k _ emp
  rw [divRename]
  have B := A.map i
  have E := B.facts.data.basis.env
  have b := Unpair.sumZero E (pad (Values.num i nu) (by decide)) emp
  have a : Pf Δ (.eq (f r) (f u)) 0 := Values.carry i eq
  let P := plus (f u) k (f u)
  let Q := plus (f u) k (f r)
  have v := Unpair.LeftProof.moveOutput (i:=f u) (j:=k) (E.push P)
    (extra P (pad (E.symm a) (by decide))) (get List.mem_cons_self)
  have t := stripAt (k:=k) (B.map (Force.addContext Δ Q)) (extra Q (plusMap i s))
    (extra Q (Unpair.prodMap i l)) (extra Q (Unpair.prodMap i h)) (get List.mem_cons_self)
  exact pad (t.inlineProof (v.inlineProof b)) (by decide)

private theorem stripLt (A : Base Γ) (s : Pf Γ (plus x y z) 0)
    (nu : Pf Γ (number u) 0) (nr : Pf Γ (number r) 0)
    (l : Pf Γ (prodF D u x) 0) (h : Pf Γ (prodF D r z) 0) (lt : Pf Γ (.mem u r) 0) :
    Pf Γ (Div D y) (2^227+900000) := by
  have gap := Difference.forward A.facts.data A.facts.difference (pad nu (by decide))
    (pad nr (by decide)) (pad lt (by decide))
  refine pad (Difference.takeGap (p:=Div D y) (e:=2^227+800000) gap (divSizeSmall ..) ?_) (by decide)
  intro m Δ f i j k _ _ v
  rw [divRename]
  exact stripAt (A.map i) (plusMap i s) (Unpair.prodMap i l) (Unpair.prodMap i h) v

private theorem stripRows (A : Base Γ) (nz : Pf Γ (successor o D) 0)
    (s : Pf Γ (plus x y z) 0) (nu : Pf Γ (number u) 0) (nr : Pf Γ (number r) 0)
    (l : Pf Γ (prodF D u x) 0) (h : Pf Γ (prodF D r z) 0) :
    Pf Γ (Div D y) (2^228) := by
  let P := HF.Formula.eq r u
  let Q := HF.Formula.mem u r
  have a := stripEq (A.map (Force.addContext Γ P)) (extra P s) (extra P nu)
    (extra P l) (extra P h) (get List.mem_cons_self)
  have b := stripLt (A.map (Force.addContext Γ Q)) (extra Q s) (extra Q nu)
    (extra Q nr) (extra Q l) (extra Q h) (get List.mem_cons_self)
  exact pad (splitAt (quotientOrder A nz s nu nr l h) a b (of_decide_eq_true rfl)
    (of_decide_eq_true rfl) (divSizeSmall ..)) (by decide)

theorem strip (A : Base Γ) (nz : Pf Γ (successor o D) 0) (s : Pf Γ (plus x y z) 0)
    (l : Pf Γ (Div D x) 0) (r : Pf Γ (Div D z) 0) : Pf Γ (Div D y) (2^229) := by
  refine pad (divOpen (q:=Div D y) (e:=2^228+128) l ((divSizeSmall ..).trans (by decide)) ?_) (by decide)
  intro m Δ f i u nu a
  rw [divRename]
  have b := Values.carry i r
  rw [divRename] at b
  refine pad (divOpen (q:=Div (f D) (f y)) (e:=2^228) b
    ((divSizeSmall ..).trans (by decide)) ?_) (by decide)
  intro m' Θ g j v nv c
  rw [divRename]
  have h := Force.comp i j
  have a' := Unpair.prodMap j a
  have nz' := Values.succMap h nz
  have s' := plusMap h s
  exact stripRows (A.map h) nz' s' (Values.num j nu) nv a' c

end Q5Bounds.Frontend.SetProof.Row.MP.Witness.Reach.Pure
end
