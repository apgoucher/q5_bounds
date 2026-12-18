import Q5Bounds.Q5.Lower.Frontend.CodeRowMPReachRemove
import Q5Bounds.Q5.Lower.Frontend.CodeRowMPReachOther

/-! # Cancelling a modulus by its distance from the divisor

For D x = B v, compute D v and |B-D| v. Distributivity writes the
larger multiple of D as the smaller plus the latter product. Strip
the smaller multiple and then remove the two factors of the gap.
-/
noncomputable section
namespace Q5Bounds.Frontend.SetProof.Row.MP.Witness.Reach.Pure
open Q5Bounds.Q5.Lower
open LaverWA0 VonNeumannArithmetic
open CodeInduction
open Source.Forcing Source.Forcing.Arithmetic.Test
open SetArithmetic (rename two three)
open GraphKit (depth depth_and depth_rename depth_ex)
open AddSeed (Pf ap get extra pad raise)
open DecoderArithmetic
open Values (carry room fit bind closedMap)
open DecoderLookup (mpTest mpAssoc mpDist)
open Source.Forcing.Arithmetic (prodF)
open private Line.rename_ex Line.rename_and Line.rename_comp Line.rename_number Line.rename_num
  from Q5Bounds.Q5.Lower.Frontend.CodeLineTheory
open DecoderArithmetic (Build done)

open Definable (pairAt reach)
variable {n m d e : Nat} {Γ : List (HF.Formula n)} {Δ : List (HF.Formula m)}
  {f : Fin n → Fin m} {p q : HF.Formula n} {a b i j x y z t l r M u v w X B D s O : Fin n}

private theorem stripWith (A : Base Γ) (nz : Pf Γ (successor O D) 0)
    (h : Pf Γ (plus x y z) (2^226)) (l : Pf Γ (Div D x) 548)
    (r : Pf Γ (Div D z) 548) : Pf Γ (Div D y) (2^230) := by
  let P := plus x y z
  let Q := Div D x
  let R := Div D z
  have k := Force.comp (Force.addContext Γ P)
    (Force.comp (Force.addContext (P :: Γ) Q) (Force.addContext (Q :: P :: Γ) R))
  have t := strip (x:=x) (y:=y) (z:=z) (A.map k) (extra R (extra Q (extra P nz)))
    (get (.tail _ (.tail _ List.mem_cons_self))) (get (.tail _ List.mem_cons_self))
    (get List.mem_cons_self)
  exact pad (((t.inlineProof (extra Q (extra P r))).inlineProof (extra P l)).inlineProof h)
    (by decide)

private theorem dividedGap (A : Base Γ) (nz : Pf Γ (successor O D) 0)
    (nx : Pf Γ (number x) 512) (nv : Pf Γ (number v) 512)
    (dx : Pf Γ (prodF D x w) 0) (bv : Pf Γ (prodF B v w) 0)
    (dv : Pf Γ (prodF D v u) 24) (pv : Pf Γ (prodF y v r) 24)
    (g : Pf Γ (plus D y B) 0 ∨ Pf Γ (plus B y D) 0) : Pf Γ (Div D r) (2^230) := by
  have a := divIntro nx dx
  have b := divIntro nv dv
  rcases g with g | g
  · exact stripWith A nz (dist A (pad g (by decide)) (pad dv (by decide))
      (pad pv (by decide)) (pad bv (by decide))) b a
  · exact stripWith A nz (dist A (pad g (by decide)) (pad bv (by decide))
      (pad pv (by decide)) (pad dv (by decide))) a b

private theorem removeWith (A : Base Γ) (m : Mod Γ M i s z D)
    (p : Pf Γ (prodF M t y) 0) (u : Pf Γ (prodF y v r) 24)
    (q : Pf Γ (Div t M) (2^227)) (h : Pf Γ (Div D r) (2^230)) :
    Pf Γ (Div D v) (2^231+2^230+2^228) := by
  let P := prodF y v r
  let Q := Div t M
  let R := Div D r
  have k := Force.comp (Force.addContext Γ P)
    (Force.comp (Force.addContext (P :: Γ) Q) (Force.addContext (Q :: P :: Γ) R))
  have c := removeBoth (v:=v) (w:=r) (A.map k) (m.map k) (extra R (extra Q (extra P p)))
    (get (.tail _ (.tail _ List.mem_cons_self))) (get (.tail _ List.mem_cons_self))
    (get List.mem_cons_self)
  exact pad (((c.inlineProof (extra Q (extra P h))).inlineProof (extra P q)).inlineProof u)
    (by decide)

theorem cross : Cross := by
  intro n Γ M i s z D B v w x t y A m nx nv dx bv p q g
  refine pad (Values.pick (p:=Div D v) (e:=2^231+2^230+2^228+256) Values.mulSize
    (A.facts.data.mulAt (Ring.input dx) nv) ((divSizeSmall ..).trans (by decide)) ?_) (by decide)
  intro n₁ Δ f k u _ dv
  rw [divRename]
  have ny := Commutative.mulNumber (pad p (by decide))
  refine pad (Values.pick (p:=Div (f D) (f v)) (e:=2^231+2^230+2^228) Values.mulSize
    ((A.map k).facts.data.mulAt (Values.num k ny) (Values.num k nv))
    ((divSizeSmall ..).trans (by decide)) ?_) (by decide)
  intro n₂ Θ h j r _ pv
  rw [divRename]
  have l := Force.comp k j
  have dv' := Unpair.prodMap j dv
  have g' : Pf Θ (plus (h (f D)) (h (f y)) (h (f B))) 0 ∨
      Pf Θ (plus (h (f B)) (h (f y)) (h (f D))) 0 :=
    g.elim (fun c => .inl (Unpair.plusMap j (Unpair.plusMap k c)))
      (fun c => .inr (Unpair.plusMap j (Unpair.plusMap k c)))
  have d := dividedGap (A.map l) (Values.succMap l m.last) (Values.num l nx)
    (Values.num l nv) (Unpair.prodMap l dx) (Unpair.prodMap l bv)
    dv' pv g'
  exact removeWith (A.map l) (m.map l) (Unpair.prodMap l p) pv (divMapAt l q) d

end Q5Bounds.Frontend.SetProof.Row.MP.Witness.Reach.Pure
end
