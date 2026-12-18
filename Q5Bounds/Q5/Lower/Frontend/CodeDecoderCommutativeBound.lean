import Q5Bounds.Q5.Lower.Frontend.CodeDecoderCommutative

/-! # Sum bounds and positive product bounds

The positive factor is a successor m of u. First take t = u q,
then v = t + q. The left multiplication step proves v = m q.
The right argument bound on the sum transfers to the product by
uniqueness of the last graph. -/
noncomputable section
namespace Q5Bounds.Frontend.SetProof.DecoderArithmetic.Commutative
open Q5Bounds.Q5.Lower
open LaverWA0 VonNeumannArithmetic
open CodeInduction
open Source.Forcing.Arithmetic (prodF)
open Source.Forcing.Arithmetic.Test (pairF)
open SetArithmetic (rename two three)
open GraphKit (depth depth_and depth_rename depth_ex)
open private Line.rename_ex Line.rename_and Line.rename_number Line.rename_plus
  Line.rename_prod Line.rename_pair Line.rename_comp
  from Q5Bounds.Q5.Lower.Frontend.CodeLineTheory
open AddSeed
open Values (Data carry closedMap bind room fit num succMap)
open AddAdvance (successorTest sameSucc congrFull)
variable {n m d e : Nat} {Γ : List (HF.Formula n)} {p q : HF.Formula n}
    {Δ : List (HF.Formula m)} {f : Fin n → Fin m}
    {x y z w a b i j t u v r s c : Fin n}
open private Unpair.plusDepth Unpair.prodDepth from Q5Bounds.Q5.Lower.Frontend.CodeDecoderUnpairIntro
open Unpair (before plusMap plusNumber left right splitAt)

open Unpair (prodMap sumZero advanceSum)
open Unpair.LeftProof (Compare AddInd)
open Values (rel renRel relMap)

theorem transfer (E : Env Γ) (h : Pf Γ (before x t) d)
    (eq : Pf Γ (.eq t y) e) : Pf Γ (before x y) (max d e+100) := by
  let p := HF.Formula.mem x t
  let q := HF.Formula.eq x t
  have l : Pf (p :: Γ) p 0 := get List.mem_cons_self
  have r : Pf (q :: Γ) q 0 := get List.mem_cons_self
  have u := ap (extra p (E.mem (E.refl x) eq)) l
  have v := (E.push q).trans r (extra q eq)
  have a := left (q:=.eq x y) u (of_decide_eq_true rfl) (of_decide_eq_true rfl)
  have b := right (p:=.mem x y) v (of_decide_eq_true rfl) (of_decide_eq_true rfl)
  exact pad (splitAt h a b (of_decide_eq_true rfl) (of_decide_eq_true rfl)
    (of_decide_eq_true rfl)) (by omega)

theorem firstSum (A : Data Γ) (C : Compare Γ) (J : Difference.Ind Γ)
    (p : Pf Γ (plus x y z) 48) : Pf Γ (before x z) 22150 := by
  have n := Difference.guards p
  have g := Difference.induct A J n.1 n.2
  have r := g.left (fit ((Difference.pointSize ..).trans (by decide)))
  refine Difference.takeSum (p:=before x z) (e:=22102) r (of_decide_eq_true rfl) ?_
  intro m Δ f k t u h
  have eq := Unpair.LeftProof.sameAdd (A.map k) (closedMap k C) (pad u (by decide)) (plusMap k p)
  exact transfer (A.map k).basis.env h eq

theorem secondSum (A : Data Γ) (C : Compare Γ) (L : Unpair.Left Γ) (D : AddInd Γ)
    (I : Ind Γ) (J : Difference.Ind Γ) (p : Pf Γ (plus x y z) 48) :
    Pf Γ (before y z) (2^219+22150) := by
  let q := plus y x z
  have k := Force.addContext Γ q
  have n := Difference.guards p
  have g := addSmall A C L D I n.1 n.2 p
  have l := firstSum (x:=y) (y:=x) (z:=z) (A.map k) (closedMap k C) (closedMap k J)
    (get List.mem_cons_self)
  exact l.inlineProof g

private theorem atProduct (A : Data Γ) (C : Compare Γ) (L : Unpair.Left Γ) (D : AddInd Γ)
    (I : Ind Γ) (J : Difference.Ind Γ)
    (su : Pf Γ (successor u b) 48) (p : Pf Γ (prodF b x y) 48)
    (r : Pf Γ (prodF u x t) 24) (a : Pf Γ (plus t x z) 24) :
    Pf Γ (before x y) (2^219+22250) := by
  have h := secondSum A C L D I J (pad a (by decide))
  have m := L.atRow (pad su (by decide)) (pad r (by decide)) (pad a (by decide))
  let q := prodF b x z
  have k := Force.addContext Γ q
  have v := Unpair.LeftProof.sameMul (u:=z) (A.map k) (closedMap k C)
    (get List.mem_cons_self) (extra q p)
  have w := v.inlineProof m
  exact pad (transfer A.basis.env h w) (by decide)

theorem bound (A : Data Γ) (C : Compare Γ) (L : Unpair.Left Γ) (D : AddInd Γ)
    (I : Ind Γ) (J : Difference.Ind Γ) (nq : Pf Γ (number x) 512) (nu : Pf Γ (number u) 512)
    (su : Pf Γ (successor u b) 48) (p : Pf Γ (prodF b x z) 48) :
    Pf Γ (before x z) (2^220) := by
  have a := A.mulAt nu nq
  refine pad (Values.pick (p:=before x z) (e:=2^219+22298) Values.mulSize a
    (of_decide_eq_true rfl) ?_) (by decide)
  intro m Δ f k t nt h
  have r : Pf Δ (prodF (f u) (f x) t) 24 := h
  have g := (A.map k).sum (pad nt (by decide)) (num k nq)
  refine pad (Values.pick (p:=rename f (before x z)) (e:=2^219+22250) Values.addSize g
    (of_decide_eq_true rfl) ?_) (by decide)
  intro l Θ g' j v nv s
  have c := Force.comp k j
  have w := prodMap j r
  have t : Pf Θ (plus (g' t) (g' (f x)) v) 24 := s
  exact atProduct (A.map c) (closedMap c C) (L.map c) (closedMap c D)
    (closedMap c I) (closedMap c J) (succMap c su) (prodMap c p) w t

private theorem squareAtZero (A : Data Γ) (C : Compare Γ) (nx : Pf Γ (number x) 512)
    (m : Pf Γ (prodF x x y) 48) (e : Pf Γ (empty x) 24) : Pf Γ (before x y) 18150 := by
  have h := productSeed A.basis.env nx e
  let q := prodF x x x
  have k := Force.addContext Γ q
  have t := Unpair.LeftProof.sameMul (u:=x) (A.map k) (closedMap k C)
    (get List.mem_cons_self) (extra q m)
  exact right (p:=.mem x y) (t.inlineProof h) (of_decide_eq_true rfl) (of_decide_eq_true rfl)

theorem square (A : Data Γ) (C : Compare Γ) (L : Unpair.Left Γ) (D : AddInd Γ)
    (I : Ind Γ) (J : Difference.Ind Γ) (nx : Pf Γ (number x) 512)
    (m : Pf Γ (prodF x x y) 48) : Pf Γ (before x y) (2^221) := by
  have h := decompose A C L D I nx
  let p := empty x
  let q := pred x
  have k := Force.addContext Γ p
  have l := squareAtZero (A.map k) (closedMap k C) (extra p nx) (extra p m)
    (get List.mem_cons_self)
  let a := andF (number 0) (successor 0 x.succ)
  have f := Force.comp (Force.addContext Γ q) (bind _ a)
  have t : Pf (a :: (q :: Γ).map (rename Fin.succ)) a 0 := get List.mem_cons_self
  have b := bound (A.map f) (closedMap f C) (L.map f) (closedMap f D) (closedMap f I)
    (closedMap f J) (num f nx) (u:=0) (pad (t.left (of_decide_eq_true rfl)) (by decide))
    (pad (t.right (of_decide_eq_true rfl)) (by decide)) (prodMap f m)
  have e : Pf (q :: Γ) q 0 := get List.mem_cons_self
  have r := e.exE (p:=a) (q:=before x y) b (of_decide_eq_true rfl) (of_decide_eq_true rfl)
  exact pad (splitAt h l r (of_decide_eq_true rfl) (of_decide_eq_true rfl)
    (of_decide_eq_true rfl)) (by decide)

end Q5Bounds.Frontend.SetProof.DecoderArithmetic.Commutative
end
