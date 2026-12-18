import Q5Bounds.Q5.Lower.Frontend.CodeDecoderDifferenceInduction

/-! # Strict comparison from a positive difference

Open an output of x+i together with the bound on x. The successor
test gives membership in the successor output. Its identification
with the given endpoint uses uniqueness of addition. -/
noncomputable section
namespace Q5Bounds.Frontend.SetProof.DecoderArithmetic.Difference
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
    {x y z w a b i j t u v r s : Fin n}
open private Unpair.plusDepth Unpair.prodDepth from Q5Bounds.Q5.Lower.Frontend.CodeDecoderUnpairIntro
open Unpair (before plusMap plusNumber left right splitAt)

open Unpair.LeftProof (Compare sameAdd)

private theorem update (A : Data Γ) (h : Pf Γ (plus x i u) 24)
    (s : Pf Γ (successor i t) 48) (w : Pf Γ (successor u v) 24) :
    Pf Γ (plus x t v) 1368 := by
  let p := successor i t
  have q := Unpair.advanceSum (v:=v) (j:=t) (A.map (Force.addContext Γ p))
    (pad (extra _ h) (by decide)) (get List.mem_cons_self) (extra _ w)
  exact q.inlineProof s

private theorem endMember (A : Data Γ) (C : Compare Γ) (s : Pf Γ (successor i t) 48)
    (p : Pf Γ (plus x t y) 48) (a : Pf Γ (plus x i u) 24) (b : Pf Γ (before x u) 24) :
    Pf Γ (.mem x y) 22061 := by
  refine Values.pickSucc (p:=.mem x y) (e:=22013) A (pad (plusNumber a) (by decide))
    (of_decide_eq_true rfl) ?_
  intro m Δ f k v nv w
  have E := (A.map k).basis.env
  have q := update (A.map k) (plusMap k a) (succMap k s) w
  have h := sameAdd (A.map k) (closedMap k C) (pad q (by decide)) (plusMap k p)
  have l := ap (successorTest (pad w (by decide)) (f x)).2 (carry k b)
  exact ap (E.mem (E.refl (f x)) h) l

theorem reverseSmall (A : Data Γ) (C : Compare Γ) (I : Ind Γ)
    (nn : Pf Γ (number i) 512) (s : Pf Γ (successor i t) 48) (p : Pf Γ (plus x t y) 48) :
    Pf Γ (.mem x y) 22109 := by
  have l := induct A I (guards p).1 nn
  have u := l.left (fit ((pointSize ..).trans (by decide)))
  refine takeSum (p:=.mem x y) (e:=22061) u (of_decide_eq_true rfl) ?_
  intro m Δ f k z a b
  exact endMember (A.map k) (closedMap k C) (succMap k s) (plusMap k p) a b

theorem reverse (A : Data Γ) (C : Compare Γ) (I : Ind Γ)
    (nn : Pf Γ (number i) 512) (s : Pf Γ (successor i t) 48) (p : Pf Γ (plus x t y) 48) :
    Pf Γ (.mem x y) 65536 :=
  pad (reverseSmall A C I nn s p) (by decide)

theorem backward (A : Data Γ) (C : Compare Γ) (I : Ind Γ)
    (g : Pf Γ (gap x y) 48) : Pf Γ (.mem x y) 22205 := by
  refine takeGap (p:=.mem x y) (e:=22109) g (of_decide_eq_true rfl) ?_
  intro m Δ f k i t ni s p
  exact reverseSmall (A.map k) (closedMap k C) (closedMap k I)
    (pad ni (by decide)) (pad s (by decide)) (pad p (by decide))

end Q5Bounds.Frontend.SetProof.DecoderArithmetic.Difference
end
