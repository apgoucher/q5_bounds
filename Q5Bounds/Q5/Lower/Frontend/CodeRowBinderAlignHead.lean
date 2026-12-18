import Q5Bounds.Q5.Lower.Frontend.CodeRowBinderAlignRead
import Q5Bounds.Q5.Lower.Frontend.CodeRowUnaryLookupTop

/-! # The free variable at index zero becomes the head of the bound stack -/
noncomputable section
namespace Q5Bounds.Frontend.SetProof.Row.Unary.Alignment
open Q5Bounds.Q5.Lower
open Q5Bounds.Choice.SetForcing.Certificate (tripleF)
open LaverWA0 VonNeumannArithmetic
open CodeInduction
open SetArithmetic (rename two three)
open GraphKit (depth depth_and depth_ex depth_rename)
open Strong (Pf K get pad extra carry fit room ap bind)
open HistoryAgreement.Graph (Ground)
open DecoderLookup (orderedDepth)
open private Line.rename_and Line.rename_ex Line.rename_comp
  from Q5Bounds.Q5.Lower.Frontend.CodeLineTheory
variable {n m d e : Nat} {Γ : List (HF.Formula n)}
    {f : Fin n → Fin m} {p q : HF.Formula n} {R : HF.Formula (n+2)} {formula : Bool}
    {U D a b c i j r s x y u v L T w z N t l h : Fin n}

open Propositional (law)
open MP (sat satMap satDepth)
open Rejection.Term (tripleMap)
open Source.Forcing.Arithmetic.Test (tagged numeralF pairF)
open MP.Witness.Reach (Base)
open DecoderLookup (entryDepth iffF iffDepth)
open Rejection.Trail (Fits done)
open private Line.rename_num Line.rename_pair Line.rename_number
  from Q5Bounds.Q5.Lower.Frontend.CodeLineTheory
variable {Δ : List (HF.Formula m)} {P : HF.Formula n}
namespace Shifted

private theorem boundNumber (h : Pf Γ (tagged 0 c i) 0) : Pf Γ (number c) 2200 := by
  refine pad (MP.Tag.openTag (p:=number c) (e:=2100) (by decide) h
    (of_decide_eq_true rfl) ?_) (by decide)
  intro m Δ g j t _ q
  have k := MP.Witness.Reach.Grow.outputGuard (Γ:=pairF t (g i) (g c) :: Δ)
    (x:=t) (y:=g i) (z:=g c) (AddSeed.get List.mem_cons_self)
  exact pad ((k.enlarge (show AddSeed.K ≤ Strong.K by decide) le_rfl).inlineProof q) (by decide)

private theorem valueMap (E : Order.EqEnv Γ) (p : Pf Γ (tripleF T b t h) 0)
    (e : Pf Γ (.eq y h) 0) : Pf Γ (tripleF T b t y) 500 := by
  let f : Fin 4 → Fin n := Fin.cases T (three b t h)
  let g : Fin 4 → Fin n := Fin.cases T (three b t y)
  have refl (z : Fin n) : Pf Γ (.eq z z) 5 :=
    pad (Order.AtRank.refl (by decide) E z) (by decide)
  have q : Order.AtRank.Agree Strong.K Γ f g 5 := by
    refine Fin.cases ?_ (Fin.cases ?_ (Fin.cases ?_ (Fin.cases ?_ fun i => i.elim0)))
    · exact ⟨refl T,refl T⟩
    · exact ⟨refl b,refl b⟩
    · exact ⟨refl t,refl t⟩
    exact ⟨Order.AtRank.symm (by decide) E e,pad e (by decide)⟩
  have z := Order.AtRank.congr E (tripleF 0 1 2 3) (of_decide_eq_true rfl) _ _ q (by decide)
  exact pad (ap z p) (of_decide_eq_true rfl)

theorem readHead (F : Shifted Γ U T t h s N)
    (paid : Order.closed n Rejection.Term.law ∈ Γ) (head : Pf Γ (.mem h U) 0)
    (p : Pf Γ (successor L N) 0) (nL : Pf Γ (number L) 512)
    (stack : Pf Γ (ordered h x t) 0) (ez : Pf Γ (empty z) 0) (ei : Pf Γ (empty i) 0)
    (a' : Pf Γ (tagged 1 a i) 0) (b' : Pf Γ (tagged 0 b z) 0)
    (v : Pf Γ (tripleF T a s y) 0) :
    Pf Γ (tripleF T b t y) (2^237+2^234) := by
  let P := empty i
  have u := (F.base.facts.data.basis.env.push P).zero (x:=i) (AddSeed.get List.mem_cons_self)
  have ni := (u.enlarge (show AddSeed.K ≤ Strong.K by decide) le_rfl).inlineProof ei
  have read := F.output paid head (pad ni (by decide)) a' (headBelow F.base nL p ei) v
  let R := shiftValue T t h i y
  have q := atZero (F.base.map (Force.addContext Γ R)) (pad (extra R ei) (by decide))
    (T:=T) (t:=t) (h:=h) (x:=y) (get List.mem_cons_self)
  have e := q.inlineProof read
  let C := number b
  have g := F.map (Force.addContext Γ C)
  have body := Lookup.top g.base g.ground g.paid g.terms g.live (extra C head)
    (extra C stack) (a:=b) (get List.mem_cons_self) (extra C b') (extra C ez)
  have out := body.inlineProof (boundNumber b')
  let B := tripleF T b t h
  let Q := HF.Formula.eq y h
  have r := valueMap ((F.base.eq.push B).push Q) (T:=T) (b:=b) (t:=t) (h:=h)
    (get (.tail _ List.mem_cons_self)) (y:=y) (get List.mem_cons_self)
  exact pad ((r.inlineProof (extra B e)).inlineProof out) (by decide)

theorem head (F : Shifted Γ U T t h s N)
    (paid : Order.closed n Rejection.Term.law ∈ Γ) (head : Pf Γ (.mem h U) 0)
    (p : Pf Γ (successor L N) 0) (nL : Pf Γ (number L) 512)
    (stack : Pf Γ (ordered h x t) 0) (ez : Pf Γ (empty z) 0) :
    Pf Γ (oldHead T s t z) (2^237+2^234+24) := by
  refine headIntro (d:=2^237+2^234+18) ?_
  intro m Δ f j i ni
  refine portIntro (d:=2^237+2^234) (by decide) (by decide) ?_
  intro l Θ g r a b y ta tb v
  have w := Force.comp j r
  have o := carry w stack
  rw [Order.renameOrdered] at o
  exact (F.map w).readHead (L:=g (f L)) (x:=g (f x)) (z:=g (f z)) (DecoderArithmetic.Values.closedMap w paid) (carry w head)
    (carry w p) (MP.numMap (f:=g ∘ f) w nL) o (carry w ez) (carry r ni) ta tb v

end Shifted
end Q5Bounds.Frontend.SetProof.Row.Unary.Alignment
