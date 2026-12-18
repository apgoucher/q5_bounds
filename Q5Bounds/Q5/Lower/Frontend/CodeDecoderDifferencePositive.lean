import Q5Bounds.Q5.Lower.Frontend.CodeDecoderDifferenceWitness

/-! # Positive differences and inclusions at a successor index

At the equality boundary the new gap is one. In the strict case use
the old positive difference as the new predecessor. The graph guard
on this argument supplies the required numerical witness. -/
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

private theorem addOne (A : Data Γ) (g : Pf Γ (plus x t x) 4098)
    (a : Pf Γ (successor t u) 24) (b : Pf Γ (successor x j) 1100) :
    Pf Γ (plus x u j) 6518 := by
  let p := plus x t x
  let q := successor x j
  have h := Unpair.advanceSum (x:=x) (z:=x) (v:=j)
    ((A.map (Force.addContext Γ p)).map (Force.addContext _ q))
    (get (.tail _ List.mem_cons_self)) (extra q (extra p a)) (get List.mem_cons_self)
  exact (h.inlineProof (extra p b)).inlineProof g

theorem one (A : Data Γ) (nx : Pf Γ (number x) 512)
    (s : Pf Γ (successor x j) 1100) : Pf Γ (gap x j) 6686 := by
  refine Values.pickZero (p:=gap x j) (e:=6638) A ((gapSize ..).trans (by decide)) ?_
  intro m Δ f k t nt e
  rw [gapMap]
  have h := Unpair.sumZero (A.map k).basis.env (pad (num k nx) (by decide)) e
  refine Values.pickSucc (p:=gap (f x) (f j)) (e:=6590) (A.map k) (pad nt (by decide))
    ((gapSize ..).trans (by decide)) ?_
  intro l Θ g h' u nu st
  rw [gapMap]
  have q := addOne ((A.map k).map h') (plusMap h' h) st (succMap h' (succMap k s))
  exact emitGap (d:=6518) (pad (num h' nt) (by decide)) (pad st (by decide)) q

theorem extend (A : Data Γ) (h : Pf Γ (gap x i) 100)
    (s : Pf Γ (successor i j) 24) : Pf Γ (gap x j) 1536 := by
  refine takeGap (p:=gap x j) (e:=1440) h ((gapSize ..).trans (by decide)) ?_
  intro m Δ f k y t ny sy a
  rw [gapMap]
  have nt := (guards (pad a (by decide))).2
  refine Values.pickSucc (p:=gap (f x) (f j)) (e:=1392) (A.map k) nt
    ((gapSize ..).trans (by decide)) ?_
  intro l Θ g h' u nu st
  rw [gapMap]
  have q := Unpair.advanceSum ((A.map k).map h') (pad (plusMap h' a) (by decide))
    st (succMap h' (succMap k s))
  exact emitGap (d:=1320) (pad (num h' nt) (by decide)) (pad st (by decide)) q

theorem atMember (b : Pf Γ (below x i) d) (h : Pf Γ (.mem z x) e) :
    Pf Γ (.mem z i) (max (d+2) e+1) := by
  have a : Pf Γ (.imp (.mem z x) (.mem z i)) (d+2) :=
    (b.allE z).enlarge (of_decide_eq_true rfl) le_rfl
  exact ap a h

theorem sameBelow (E : Env Γ) (h : Pf Γ (.eq x i) 0) : Pf Γ (below x i) 16 := by
  have v : Pf (Γ.map (rename Fin.succ)) (.eq x.succ i.succ) 0 := h.subst Fin.succ
  have g := E.fresh.mem (E.fresh.refl 0) v
  exact g.allI.enlarge (of_decide_eq_true rfl) le_rfl

theorem upBelow (h : Pf Γ (below x i) 100) (s : Pf Γ (successor i j) 24) :
    Pf Γ (below x j) 289 := by
  let p := HF.Formula.mem 0 x.succ
  have k := bind Γ p
  have b := atMember (x:=x.succ) (i:=i.succ) (z:=0) (carry k h) (get (d:=0) List.mem_cons_self)
  have g : Pf _ (before 0 i.succ) 116 :=
    left b (of_decide_eq_true rfl) (of_decide_eq_true rfl)
  have v := ap (successorTest (pad (succMap k s) (by decide)) 0).2 g
  exact v.impI.allI.enlarge (of_decide_eq_true rfl) le_rfl

private theorem inner (A : Data Γ) (s : Pf Γ (successor i j) 24)
    (old : Pf Γ (.imp (.mem x i) (positive x i)) 75) (m : Pf Γ (.mem x i) 0) :
    Pf Γ (positive x j) 1560 := by
  have h := ap old m
  have r := fit ((posSize x i).trans (by decide))
  have g := extend A (h.left r) s
  have k := upBelow (h.right r) s
  exact g.andI k (fit ((posSize ..).trans (by decide)))

private theorem edge (A : Data Γ) (nx : Pf Γ (number x) 512) (s : Pf Γ (successor i j) 24)
    (eq : Pf Γ (.eq x i) 0) : Pf Γ (positive x j) 6710 := by
  have E := A.basis.env
  have g := one A nx (Unpair.shiftSucc E (pad (E.symm eq) (by decide)) s)
  have l := upBelow (pad (sameBelow E eq) (by decide)) s
  exact g.andI l (fit ((posSize ..).trans (by decide)))

theorem positiveStep (A : Data Γ) (nx : Pf Γ (number x) 512)
    (s : Pf Γ (successor i j) 24) (old : Pf Γ (.imp (.mem x i) (positive x i)) 75) :
    Pf Γ (.imp (.mem x j) (positive x j)) 6736 := by
  let p := HF.Formula.mem x j
  let l := HF.Formula.mem x i
  let r := HF.Formula.eq x i
  have a := A.map (Force.addContext Γ p)
  have m : Pf (p :: Γ) p 0 := get List.mem_cons_self
  have f := ap (extra p (successorTest (pad s (by decide)) x).1) m
  have u := inner (a.map (Force.addContext _ l)) (extra l (extra p s))
    (extra l (extra p old)) (get List.mem_cons_self)
  have v := edge (a.map (Force.addContext _ r)) (extra r (extra p nx)) (extra r (extra p s))
    (get List.mem_cons_self)
  have t := splitAt f u v (of_decide_eq_true rfl) (of_decide_eq_true rfl)
    ((posSize ..).trans (by decide))
  apply t.impI.enlarge _ le_rfl
  have b := posSize x j
  simp only [p,price,depth,K,GroundMatrix.Terms.Addition.cap]
  omega

end Q5Bounds.Frontend.SetProof.DecoderArithmetic.Difference
end
