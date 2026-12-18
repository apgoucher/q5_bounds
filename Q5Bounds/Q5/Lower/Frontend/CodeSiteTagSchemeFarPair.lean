import Q5Bounds.Q5.Lower.Frontend.CodeSiteTagSchemeFar

/-! # Shifting two variable queries over a common stack head -/
noncomputable section
namespace Q5Bounds.Frontend.SetProof.Prepared.Tag.Scheme
open Q5Bounds.Q5.Lower
open LaverWA0 VonNeumannArithmetic
open CodeInduction Row Row.Rejection
open GraphKit (depth depth_and depth_ex depth_rename)
open Strong (Pf K fit pad carry get extra ap)
open SetArithmetic (rename)
open Row.MP (sat satMap satDepth)
open Source.Forcing.Arithmetic.Test (pairF numeralF tagged)
open Source.Forcing.Decoder (four four_map)
open MP.Witness.Reach (Base)
open Probe.Logic.Special.Alignment (bound boundMap boundSize same sameMap sameSize
  payload payloadMap payloadSize tagSmall index indexMap indexSize Address)
open private Line.rename_and Line.rename_ex Line.rename_number Line.rename_pair
  Line.rename_num Line.rename_comp from Q5Bounds.Q5.Lower.Frontend.CodeLineTheory
variable {n m d e : Nat} {Γ : List (HF.Formula n)} {Δ : List (HF.Formula m)}
    {f : Fin n → Fin m} {P Q : HF.Formula n}
    {U D T s t i j h x y a b z r w p q u v l M : Fin n} {k form : Bool}

open Probe.Logic.Special.Alignment (extendBound shiftSame)
open Unary.Alignment (Push readAgree withTagZero takeBoth)
open HistoryAgreement.Graph (Ground)
open DecoderArithmetic.Commutative (pred decompose casesF)
open Search.Reflection.Operation.Forward.Joint (adjoinF)
variable {s' t' c L R : Fin n}

open SetArithmetic (two)
theorem shiftPair (C : Push Γ U T h s t s' t') (p : Pf Γ (pairOf T s t x y) 100)
    (nx : Pf Γ (number x) 0) (ny : Pf Γ (number y) 0)
    (sx : Pf Γ (successor x i) 0) (sy : Pf Γ (successor y j) 0) :
    Pf Γ (pairOf T s' t' i j) (2^232+30000) := by
  refine pad (withTagZero (P:=pairOf T s' t' i j) (d:=2^232+19000) C.base
    (pad nx (by decide)) ((pairOfSize ..).trans (by decide)) ?_) (by decide)
  intro m Δ f e c nc tc
  rw [pairOfMap]
  refine pad (withTagZero (P:=pairOf (f T) (f s') (f t') (f i) (f j)) (d:=2^232+100)
    (C.base.map e) (pad (MP.numMap e ny) (by decide)) ((pairOfSize ..).trans (by decide)) ?_)
    (by decide)
  intro o Θ g r b nb tb
  rw [pairOfMap]
  refine pad (pairIntro (d:=2^232+32) ?_) (by decide)
  intro k Ξ u a l m _ _ tl tm
  let w := Force.comp e (Force.comp r a)
  have F := C.map w
  have v := carry w p
  rw [pairOfMap] at v
  have l₁ := MP.Tag.mapTag (Force.comp r a) tc
  have r₁ := MP.Tag.mapTag a tb
  have e₁ := pairRead v (MP.numMap (Force.comp r a) nc) (MP.numMap a nb) l₁ r₁
  have lx := MP.numMap w nx
  have ry := MP.numMap w ny
  have lz : Pf Ξ (successor (u (g (f x))) (u (g (f i)))) 0 := carry w sx
  have rz : Pf Ξ (successor (u (g (f y))) (u (g (f j)))) 0 := carry w sy
  have left : Term.SameLookup Ξ (u (g (f s'))) (u (g (f s))) l (u (g c)) := Unary.Lookup.boundTail F.base F.ground (pad F.left (by decide)) F.paid lx lz tl l₁
  have right : Term.SameLookup Ξ (u (g (f t'))) (u (g (f t))) m (u b) := Unary.Lookup.boundTail F.base F.ground (pad F.right (by decide)) F.paid ry rz tm r₁
  exact shiftSame e₁ (F.dropVal (by decide) tl l₁ left)
    (readAgree F.base F.ground F.terms F.ut' F.ut (by decide) tm r₁ right)

theorem otherStep (A : Base Γ) (h : Pf Γ (.eq i j) 0) (sx : Pf Γ (successor x i) 0) :
    Pf Γ (successor x j) 1024 := by
  have l : Order.AtRank.Agree Strong.K Γ (two x i) (two x j) 5 := by
    refine Fin.cases ?_ (Fin.cases ?_ fun i => i.elim0)
    · have r := pad (Order.AtRank.refl (k:=Strong.K) (by decide) A.eq x) (by decide : _ ≤ 5)
      exact ⟨r,r⟩
    · exact ⟨pad h (by decide),Order.AtRank.symm (by decide) A.eq h⟩
  have t := Order.AtRank.congr A.eq (successor 0 1) (of_decide_eq_true rfl) _ _ l (by decide)
  exact pad (ap t sx) (of_decide_eq_true rfl)

theorem farStep (C : Push Γ U T h s t s' t') (p : Pf Γ (far k T s t z) 80)
    (nx : Pf Γ (number x) 0) (ni : Pf Γ (number i) 0)
    (sx : Pf Γ (successor x i) 0) (out : Pf Γ ((HF.Formula.mem x z).imp .bot) 0)
    (sh : Pf Γ (shift k i j) 0) :
    Pf Γ (pairOf T s' t' i j) (2^232+33000) := by
  cases k
  · let P := HF.Formula.eq x x
    let Q := successor x j
    let e := Force.comp (Force.addContext Γ P) (Force.addContext (P::Γ) Q)
    have v := farRead (extra Q (extra P p)) (extra Q (extra P nx)) (extra Q (extra P out))
      (y:=x) (get (.tail _ List.mem_cons_self))
    have u := shiftPair (j:=j) (C.map e) v (extra Q (extra P nx)) (extra Q (extra P nx))
      (extra Q (extra P sx)) (get List.mem_cons_self)
    exact pad ((u.inlineProof (extra P (otherStep C.base sh sx))).inlineProof
      (Order.AtRank.refl (by decide) C.base.eq x)) (by decide)
  · have q := farRead p nx out (y:=i) sx
    exact pad (shiftPair (j:=j) C q nx ni sx sh) (by decide)

end Q5Bounds.Frontend.SetProof.Prepared.Tag.Scheme
end
