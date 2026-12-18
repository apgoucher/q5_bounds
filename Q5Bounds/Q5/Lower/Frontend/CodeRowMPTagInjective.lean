import Q5Bounds.Q5.Lower.Frontend.CodeRowMPTagInterval
import Q5Bounds.Q5.Lower.Frontend.CodeRowMPTagCases

/-! # Exposing the arithmetic graph as a square interval

Split at the pair graph disjunction and open the square. On the
lower branch total addition provides the unrecorded midpoint. On
the upper branch the given negative test and trichotomy furnish the
weak bound on the second argument. Each continuation gets the exact
same RowAt interface, so eliminating two graph assumptions gives
both coordinate equalities.
-/
noncomputable section
namespace Q5Bounds.Frontend.SetProof.Row.MP.Tag.Shell
open Q5Bounds.Q5.Lower
open LaverWA0 VonNeumannArithmetic
open CodeInduction DecoderArithmetic
open AddSeed
open Source.Forcing.Arithmetic (prodF)
open Source.Forcing.Arithmetic.Test (pairF)
open SetArithmetic (rename two three)
open Unpair (plusMap prodMap before plusNumber splitAt)
open Values (num carry succMap)
open GraphKit (depth depth_and depth_ex)
variable {n m d e : Nat} {Γ : List (HF.Formula n)} {Δ : List (HF.Formula m)}
  {f : Fin n → Fin m} {x y i j u v a b c k l z p q r s : Fin n}
open Values (bind room fit)
open private Unpair.plusDepth Unpair.prodDepth from Q5Bounds.Q5.Lower.Frontend.CodeDecoderUnpairIntro
open private Unpair.twoOpen Unpair.underTwo from Q5Bounds.Q5.Lower.Frontend.CodeDecoderNext

def CaseAt (Γ : List (HF.Formula n)) (x y z u v : Fin n) (d : Nat) : Prop :=
  ∀ {m : Nat} {Δ : List (HF.Formula m)} {f : Fin n → Fin m},
    Force.extend f Γ Δ → ∀ k p q, RowAt Δ k p q (f z) (f x) (f y) →
    Pf Δ (.eq (f u) (f v)) d

theorem lowCase (A : Numeric Γ) (h : Pf Γ (Unpair.lower x y z) 0)
    (use : CaseAt Γ x y z u v d) :
    Pf Γ (.eq u v) (d+3000) := by
  let p := andF (prodF y.succ y.succ 0) (plus 0 x.succ z.succ)
  have r : price (Unpair.lower x y z) ≤ AddSeed.K := by rw [price,Unpair.lowerDepth]; decide
  have l : Pf Γ (.mem x y) 24 := h.left r
  have sz : depth p ≤ 200 := by simp only [p,depth_and,Unpair.prodDepth,Unpair.plusDepth]; decide
  let Δ := p :: Γ.map (rename Fin.succ)
  have a : Pf Δ p 0 := get List.mem_cons_self
  have k := bind Γ p
  have B := A.map k
  have w := fit (sz.trans (by decide))
  have m : Pf Δ (prodF y.succ y.succ 0) 24 := a.left w
  have s : Pf Δ (plus 0 x.succ z.succ) 48 := pad (a.right w) (by decide)
  have t : Pf Δ (MulAdvance.product y.succ y.succ 0) 24 := m
  have ny : Pf Δ (number y.succ) 512 := pad (t.left
    (show price (MulAdvance.product y.succ y.succ 0) ≤ AddSeed.K by
      rw [price,MulAdvance.productDepth]; decide)) (by decide)
  have g := B.facts.data.sum (Commutative.mulNumber m) ny
  have b : Pf Δ (.eq u.succ v.succ) (max 2076 d+48) := by
    refine Values.pick (p:=.eq u.succ v.succ) Values.addSize g (of_decide_eq_true rfl) ?_
    intro a Ω f j q _ e
    have e' : Pf Ω (plus (f 0) (f y.succ) q) 48 := pad e (by decide)
    have lt := carry (Force.comp k j) l
    exact use (Force.comp k j) (f y.succ) (f 0) q
      ⟨prodMap j m,e',.low _ lt (plusMap j s)⟩
  exact pad ((h.right r).exE (p:=p) (q:=.eq u v) b
    (room (by rw [depth_ex]; omega)) (of_decide_eq_true rfl)) (by omega)

private theorem reverseOrder (A : Numeric Γ) (nx : Pf Γ (number x) 512)
    (ny : Pf Γ (number y) 512) (h : Pf Γ (.imp (.mem x y) .bot) 24) :
    Pf Γ (before y x) 4000 := by
  let t := HF.Formula.eq x y
  let q := HF.Formula.mem y x
  have s : Pf Γ (orF t q) 3769 := ap (Sum.trichotomy A nx ny) h
  have a : Pf (t :: Γ) t 0 := get List.mem_cons_self
  have b : Pf (q :: Γ) q 0 := get List.mem_cons_self
  have l : Pf (t :: Γ) (before y x) 7 := Unpair.right ((A.facts.data.basis.env.push t).symm a)
    (of_decide_eq_true rfl) (of_decide_eq_true rfl)
  have r : Pf (q :: Γ) (before y x) 13 := Unpair.left b
    (of_decide_eq_true rfl) (of_decide_eq_true rfl)
  exact pad (splitAt s l r (of_decide_eq_true rfl) (of_decide_eq_true rfl)
    (of_decide_eq_true rfl)) (by decide)

theorem highCase (A : Numeric Γ) (h : Pf Γ (Unpair.upper x y z) 0)
    (use : CaseAt Γ x y z u v d) :
    Pf Γ (.eq u v) (d+5000) := by
  let q := andF (plus (1 : Fin (n+2)) x.succ.succ 0) (plus 0 y.succ.succ z.succ.succ)
  let p := andF (prodF x.succ.succ x.succ.succ 1) q
  have r : price (Unpair.upper x y z) ≤ AddSeed.K := by rw [price,Unpair.upperDepth]; decide
  have sz : depth p ≤ 200 := by simp only [p,q,depth_and,Unpair.prodDepth,Unpair.plusDepth]; decide
  let Δ := Unpair.twoOpen Γ p
  have a : Pf Δ p 0 := get List.mem_cons_self
  have rp := fit (sz.trans (by decide))
  have rq : price q ≤ AddSeed.K := by simp only [q,price,depth_and,Unpair.plusDepth]; decide
  have k := Unpair.underTwo Γ p
  have m : Pf Δ (prodF x.succ.succ x.succ.succ 1) 24 := a.left rp
  have i : Pf Δ (plus 1 x.succ.succ 0) 48 := (a.right rp).left rq
  have j : Pf Δ (plus 0 y.succ.succ z.succ.succ) 48 := (a.right rp).right rq
  have l : Pf Γ (.imp (.mem x y) .bot) 24 := h.left r
  have e := reverseOrder (A.map k) (Difference.guards i).2 (Difference.guards j).2 (carry k l)
  let P := before y.succ.succ x.succ.succ
  have c := Force.addContext Δ P
  have w := use (Force.comp k c) x.succ.succ 1 0
    ⟨extra P m,extra P i,.high _ (get List.mem_cons_self) (extra P j)⟩
  have b : Pf (ex p :: Γ.map (rename Fin.succ)) (ex p) 0 := get List.mem_cons_self
  have t := b.exE (q:=.eq u.succ v.succ) (w.inlineProof e)
    (room (by rw [depth_ex];omega)) (of_decide_eq_true rfl)
  exact pad ((h.right r).exE (p:=ex p) (q:=.eq u v) t
    (room (by rw [depth_ex,depth_ex];omega)) (of_decide_eq_true rfl)) (by omega)

theorem expose (A : Numeric Γ) (h : Pf Γ (pairF x y z) 0)
    (use : CaseAt Γ x y z u v d) : Pf Γ (.eq u v) (d+5100) := by
  let l := Unpair.lower x y z
  let w := Unpair.upper x y z
  have t : Pf Γ (orF l w) 0 := h
  have a := Force.addContext Γ l
  have b := Force.addContext Γ w
  have g := lowCase (x:=x) (y:=y) (z:=z) (u:=u) (v:=v) (d:=d) (A.map a)
    (get List.mem_cons_self) (fun k => use (Force.comp a k))
  have j := highCase (x:=x) (y:=y) (z:=z) (u:=u) (v:=v) (d:=d) (A.map b)
    (get List.mem_cons_self) (fun k => use (Force.comp b k))
  exact pad (splitAt t g j (by rw [Unpair.lowerDepth];decide) (by rw [Unpair.upperDepth];decide)
    (of_decide_eq_true rfl)) (by omega)

open private Line.rename_pair from Q5Bounds.Q5.Lower.Frontend.CodeLineTheory

theorem project (A : Numeric Γ) (g : pairF x y z ∈ Γ) (h : pairF i j z ∈ Γ)
    (u v : Fin n) (side : (u = x ∧ v = i) ∨ (u = y ∧ v = j)) :
    Pf Γ (.eq u v) (2^224) := by
  refine pad (expose (x:=x) (y:=y) (z:=z) (d:=2^223+2^221+765100) A (get g) ?_) (by decide)
  intro m Δ f a k p q l
  have t := a _ h
  rw [Line.rename_pair] at t
  refine expose (x:=f i) (y:=f j) (z:=f z) (u:=f u) (v:=f v) (d:=2^223+2^221+760000)
    (A.map a) (get t) ?_
  intro m' Δ' f' a' k' p' q' r
  have w := coords ((A.map a).map a') (l.map a') r
  rcases side with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
  · exact w.1
  exact w.2

theorem injective : Cancellation := by
  intro n Γ U x y u v z A l r
  have a := project (x:=x) (y:=y) (i:=u) (j:=v) (z:=z) ⟨A.facts, A.laws⟩ l r
  exact ⟨(a x u (.inl ⟨rfl,rfl⟩)).enlarge (by decide) le_rfl,
    (a y v (.inr ⟨rfl,rfl⟩)).enlarge (by decide) le_rfl⟩

theorem verified : Tags := tags injective

end Q5Bounds.Frontend.SetProof.Row.MP.Tag.Shell
end
