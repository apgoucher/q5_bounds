import Q5Bounds.Q5.Lower.Frontend.CodePermutationParts

/-! # Recovering strict descendants of a syntactic condition row -/
noncomputable section
namespace Q5Bounds.Frontend.SetProof.Greatest.Permutation
open Q5Bounds.Q5.Lower
open LaverWA0 VonNeumannArithmetic
open CodeInduction
open Force (Pf K get ap pad carry comp)
open SetArithmetic (rename two three)
open GraphKit (depth depth_and depth_ex depth_rename)
open Order.Compose (iffF)
open private Line.rename_and Line.rename_ex Line.rename_comp
  from Q5Bounds.Q5.Lower.Frontend.CodeLineTheory

variable {n m d e : Nat} {Γ : List (HF.Formula n)} {Δ : List (HF.Formula m)}
    {f : Fin n → Fin m} {G T M x y z v w u a b p q : Fin n} {t : Target}
    {P Q R : HF.Formula n}
open Q5Bounds.Frontend.SetProof.Order (EqEnv extra)

open Q5Bounds.Choice.SetForcing.Term (rowF)
variable {τ τ' i i' j k a' b' y' p' q' : Fin n}

structure Row (Γ : List (HF.Formula n)) (v τ i y a p q : Fin n) : Prop where
  root : Pf Γ (ordered p q v) 48
  left : Pf Γ (ordered τ i p) 48
  right : Pf Γ (ordered y a q) 48

theorem Row.map (h : Row Γ v τ i y a p q) (r : Force.extend f Γ Δ) :
    Row Δ (f v) (f τ) (f i) (f y) (f a) (f p) (f q) :=
  ⟨carry r h.root,carry r h.left,carry r h.right⟩

theorem openRow (r : Pf Γ (rowF v τ i y a) d) (s : depth Q ≤ 4000)
    (body : ∀ {m} {Δ : List (HF.Formula m)} {f : Fin n → Fin m}, Force.extend f Γ Δ →
      ∀ p q, Row Δ (f v) (f τ) (f i) (f y) (f a) p q → Pf Δ (rename f Q) e) :
    Pf Γ Q (max d e+96) := by
  refine openPair r (by simp only [depth_and,orderedDepth]; decide) s ?_
  intro Θ u p
  have ph := Order.Compose.Hit.mk p (by simp only [depth_and,orderedDepth]; decide)
  exact body u 1 0 ⟨ph.right.right.pf,pad ph.left.pf (by decide),ph.right.left.pf⟩

private theorem sameParts (E : EqEnv Γ) (r : Pf Γ (ordered x y p) 48)
    (s : Pf Γ (ordered u v q) 48) (eq : Pf Γ (.eq p q) 560) :
    Pf Γ (.eq x u) 2048 ∧ Pf Γ (.eq y v) 2048 := by
  let P := ordered (0 : Fin 3) 1 2
  have c : depth P ≤ 2^252 := by rw [show depth P = 19 from rfl]; decide
  have m : ∀ j, Pf Γ (.eq (three x y p j) (three x y q j)) 560 := by
    exact Fin.cases (pad (E.refl x) (by decide)) (Fin.cases (pad (E.refl y) (by decide))
      (Fin.cases eq (fun i => i.elim0)))
  have a : Pf Γ (ordered x y q) 900 := by
    have l := E.substitute P c (three x y p) (three x y q) m
    have g : Pf Γ ((ordered x y p).imp (ordered x y q)) (560+69+12*19) := l
    exact pad (ap g r) (by decide)
  have out := pairInj E a s
  exact ⟨pad out.1 (by decide),pad out.2 (by decide)⟩

theorem Row.compare (l : Row Γ v τ i y a p q) (r : Row Γ v τ' i' y' a' p' q')
    (E : EqEnv Γ) : Pf Γ (.eq τ τ') 2048 ∧ Pf Γ (.eq i i') 2048 ∧
      Pf Γ (.eq y y') 2048 ∧ Pf Γ (.eq a a') 2048 := by
  have k := pairInj E l.root r.root
  have m := sameParts E l.left r.left k.1
  exact ⟨m.1,m.2,sameParts E l.right r.right k.2⟩

theorem Row.recursiveAt (l : Row Γ v τ i y a p q) (E : EqEnv Γ)
    (L : Pf Γ (layer 4 G v) 1024) : Pf Γ (uniqueAt G a) 4096 := by
  have b := (descendParts (a:=2) (d:=0) (by decide) E L (pad l.root (by decide))).2
  have c := (descendParts (a:=0) (d:=300) (by decide) E b (pad l.right (by decide))).2
  exact pad c (by decide)

theorem rowsEq (E : EqEnv Γ) (ext : Ext Γ)
    (l : Pf Γ (rowF v τ i y a) 48) (r : Pf Γ (rowF w τ' i' y' a') 48)
    (lt : Pf Γ (.eq τ τ') d) (li : Pf Γ (.eq i i') d)
    (ly : Pf Γ (.eq y y') d) (la : Pf Γ (.eq a a') d) :
    Pf Γ (.eq v w) (d+52000) := by
  refine pad (openRow (Q:=.eq v w) l (e:=d+51500) (of_decide_eq_true rfl) ?_) (by omega)
  intro m Δ f u p q a₀
  have r' : Pf Δ (rowF (f w) (f τ') (f i') (f y') (f a')) 48 := carry u r
  refine pad (openRow (Q:=.eq (f v) (f w)) r' (e:=d+51000)
    (of_decide_eq_true rfl) ?_) (by omega)
  intro s Θ g j p' q' b₀
  have x := a₀.map j
  have z := comp u j
  have k := E.map z
  have h := ext.map z
  have b₁ := pairsEq k h (pad x.left (by decide)) (pad b₀.left (by decide)) (carry z lt) (carry z li)
  have b₂ := pairsEq k h (pad x.right (by decide)) (pad b₀.right (by decide)) (carry z ly) (carry z la)
  exact pairsEq k h (pad x.root (by decide)) (pad b₀.root (by decide)) b₁ b₂
end Q5Bounds.Frontend.SetProof.Greatest.Permutation
end
