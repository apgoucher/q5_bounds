import Q5Bounds.Q5.Lower.Frontend.CodeRowInputLeft

/-! # Numerical trichotomy for the row tag

The induction index need not be numerical. In the third successor case
use the comparison lemma at the fixed numerical argument instead.
-/
noncomputable section
namespace Q5Bounds.Frontend.SetProof.Row.Input
open Q5Bounds.Q5.Lower
open LaverWA0 VonNeumannArithmetic
open CodeInduction DecoderArithmetic
open DecoderArithmetic.Unpair (Comparisons before splitAt left right)
open private Unpair.beforeStart Unpair.beforeStep from
  Q5Bounds.Q5.Lower.Frontend.CodeDecoderNextOrder
open GraphKit (depth)
open Recognize (compareAt comparison whereAt)
open AddSeed
open SetArithmetic (rename)
open private Line.rename_number from Q5Bounds.Q5.Lower.Frontend.CodeLineTheory
variable {n d : Nat} {Γ : List (HF.Formula n)} {a i j : Fin n}

def orderSep := Values.sep (compareAt 1 0)

private theorem reverseBefore (E : Env Γ) (b : Pf Γ (before i a) d) :
    Pf Γ (compareAt a i) (max d 20+24) := by
  let p := HF.Formula.mem i a
  let q := HF.Formula.eq i a
  have t : Pf (p :: Γ) p 0 := get List.mem_cons_self
  have e : Pf (q :: Γ) q 0 := get List.mem_cons_self
  have x : Pf (p :: Γ) (compareAt a i) 4 :=
    right (right t (of_decide_eq_true rfl) (of_decide_eq_true rfl))
      (of_decide_eq_true rfl) (of_decide_eq_true rfl)
  have y : Pf (q :: Γ) (compareAt a i) 20 :=
    right (left ((E.push q).symm e) (of_decide_eq_true rfl) (of_decide_eq_true rfl))
      (of_decide_eq_true rfl) (of_decide_eq_true rfl)
  exact splitAt b x y (of_decide_eq_true rfl) (of_decide_eq_true rfl) (of_decide_eq_true rfl)

private theorem initialOrder (A : Values.Data Γ) (C : Comparisons Γ)
    (na : Pf Γ (number a) 512) (e : Pf Γ (empty i) 24) :
    Pf Γ (compareAt a i) 3072 := by
  have c : Values.Cases Γ (before 1 0) i 320 := by
    refine ⟨by decide +kernel,?_,?_⟩
    · intro m Δ f k u z
      exact Unpair.beforeStart (A.map k).basis.env (Values.carry k e) z
    intro m Δ f k u v s h
    exact Unpair.beforeStep (a:=f i) s h
  have t : Pf Γ (before i a) 1016 := c.induct A.seed C.empty na
  exact pad (reverseBefore A.basis.env t) (by decide)

private theorem advanceOrder (A : Values.Data Γ) (C : Comparisons Γ)
    (na : Pf Γ (number a) 512) (s : Pf Γ (successor i j) 24)
    (h : Pf Γ (compareAt a i) 51) : Pf Γ (compareAt a j) 3072 := by
  let p := HF.Formula.mem a i
  let q := HF.Formula.eq a i
  let r := HF.Formula.mem i a
  let v := orF q r
  have run {Δ : List (HF.Formula n)} (inc : ∀ u ∈ Γ, u ∈ Δ)
      (b : Pf Δ (before a i) 51) : Pf Δ (compareAt a j) 320 := by
      have u := ap ((AddAdvance.successorTest (pad s (by decide)) a).2.weaken inc) b
      exact pad (left (q:=orF (.eq a j) (.mem j a)) u
        (of_decide_eq_true rfl) (of_decide_eq_true rfl)) (by decide)
  have f : Pf (p :: Γ) p 0 := get List.mem_cons_self
  have g : Pf (q :: v :: Γ) q 0 := get List.mem_cons_self
  have x := run (Δ:=p :: Γ) (fun _ h => .tail _ h)
    (pad (left (q:=q) f (of_decide_eq_true rfl) (of_decide_eq_true rfl)) (by decide))
  have y := run (Δ:=q :: v :: Γ) (fun _ h => .tail _ (.tail _ h))
    (pad (right (p:=p) g (of_decide_eq_true rfl) (of_decide_eq_true rfl)) (by decide))
  have k := Force.comp (Force.addContext Γ v) (Force.addContext _ r)
  have z := Unpair.successorBelow (A.map k) (C.map k) (extra r (extra v s))
    (extra r (extra v na)) (get List.mem_cons_self)
  have o := reverseBefore (A.map k).basis.env z
  have t : Pf (v :: Γ) v 0 := get List.mem_cons_self
  have l := splitAt t y o (of_decide_eq_true rfl) (of_decide_eq_true rfl) (of_decide_eq_true rfl)
  exact pad (splitAt h x l (of_decide_eq_true rfl) (of_decide_eq_true rfl)
    (of_decide_eq_true rfl)) (by decide)

private theorem compare (A : Values.Data Γ) (C : Comparisons Γ)
    (u : Order.closed n orderSep ∈ Γ) (na : Pf Γ (number a) 512) (ni : Pf Γ (number i) 512) :
    Pf Γ (compareAt a i) 3768 := by
  have c : Values.Cases Γ (compareAt 1 0) a 3072 := by
    refine ⟨by decide +kernel,?_,?_⟩
    · intro m Δ f k x z
      exact initialOrder (a:=f a) (i:=x) (A.map k) (C.map k) (Values.num k na) z
    intro m Δ f k x y s h
    exact advanceOrder (a:=f a) (A.map k) (C.map k) (Values.num k na) s h
  exact c.induct A.seed u ni

theorem trichotomy (A : Values.Data Γ) (C : Comparisons Γ)
    (u : Order.closed n orderSep ∈ Γ) : Pf Γ (comparison n) 3800 := by
  let Δ := number (0 : Fin (n+1)) :: Γ.map (rename Fin.succ)
  let Θ := number (0 : Fin (n+2)) :: Δ.map (rename Fin.succ)
  have b := Force.comp (Values.bind Γ (number 0)) (Values.bind Δ (number 0))
  have a : Pf Δ (number 0) 512 := get List.mem_cons_self
  have x := Values.num (Values.bind Δ (number 0)) a
  have y : Pf Θ (number 0) 512 := get List.mem_cons_self
  have z := compare (A.map b) (C.map b) (Values.closedMap b u) x y
  apply z.impI.allI.impI.allI.enlarge _ (by decide)
  have sm (x y : Fin (n+2)) : depth (compareAt x y) = 3 := rfl
  simp only [price,depth,AddAdvance.numDepth,sm]
  decide +kernel

private theorem comparisonMap {m : Nat} (f : Fin n → Fin m) :
    rename f (comparison n) = comparison m := by
  simp only [comparison,rename,Line.rename_number]
  rfl

theorem order {Ξ : List (HF.Formula 5)} (i : ∀ p ∈ arithmetic 5, p ∈ Ξ)
    (u : Order.closed 5 orderSep ∈ Ξ) :
    Children.D (whereAt Ξ) (comparison 17) Recognize.budget := by
  obtain ⟨_,_,A,C⟩ := rowData i
  have z := trichotomy A C (.tail _ u)
  have k : Pf (augmented Ξ) (Order.closed 5 (comparison 0)) 3800 := by
    rw [Order.closed,comparisonMap]
    exact z
  have h := openArithmetic (Ξ:=Ξ) (comparison 0) k
  rw [Order.closed,comparisonMap] at h
  have g := Recognize.carry (Recognize.into (opened Ξ) 7 Recognize.fields) h
  rw [comparisonMap] at g
  exact g.enlarge le_rfl (by decide)

open Source.Forcing.Arithmetic.Test (numeralF)
open Children (bindSlots)
open Recognize

structure Remaining (Ξ : List (HF.Formula 5)) : Prop where
  reject : Children.D (whereAt Ξ) overflow Recognize.budget
  mp : Children.D (.eq 5 3 :: whereAt Ξ) (twoChildren site 10 9 7) Recognize.budget
  generalize : Children.D (.eq 5 2 :: whereAt Ξ) (oneChild site 10 9 8 7) Recognize.budget
  weaken : Children.D (.eq 5 1 :: whereAt Ξ) (oneChild site 10 9 8 7) Recognize.budget
  substitute : Children.D (.eq 5 0 :: whereAt Ξ) (oneChild site 10 9 8 7) Recognize.budget
  prop : ∀ i : Nat, i < 20 →
    Children.D (numeralF 5 i :: whereAt Ξ)
      (move (Propositional.test Propositional.Layout.canonical i)) Recognize.budget
  quant : ∀ i : Nat, i < 7 →
    Children.D (numeralF 5 (20+i) :: whereAt Ξ)
      (move (bindSlots 8 (Quantified.matrix i))) Recognize.budget

theorem shared {Ξ : List (HF.Formula 5)}
    (i : ∀ p ∈ Order.closed 5 orderSep :: arithmetic 5, p ∈ Ξ)
    (L : DecoderArithmetic.Unpair.Left (augmented Ξ)) (r : Remaining Ξ) : Shared Ξ := by
  have a : ∀ p ∈ arithmetic 5, p ∈ Ξ := fun p h => i p (.tail _ h)
  obtain ⟨u,s,m⟩ := fromLeft a L
  exact ⟨⟨u,order a (i _ List.mem_cons_self),s,r.reject,r.mp,r.generalize,
    r.weaken,r.substitute⟩,m,r.prop,r.quant⟩

end Q5Bounds.Frontend.SetProof.Row.Input
end
