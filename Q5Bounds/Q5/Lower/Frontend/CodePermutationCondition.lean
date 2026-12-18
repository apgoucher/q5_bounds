import Q5Bounds.Q5.Lower.Frontend.CodePermutationIndex
import Q5Bounds.Q5.Lower.Frontend.CodeTranspose

/-! # Functionality of the two concrete permutation graphs -/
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

private abbrev matchesRow (G T x y : Fin n) :=
  ex (ex (ex (ex (ex (ex (rowMatch (up6 G) (up6 T) (up6 x) (up6 y) 5 4 3 2 1 0))))))

private theorem matchesDepth (G T x y : Fin n) : depth (matchesRow G T x y) = 66 := by
  simp only [matchesRow,depth_ex,rowMatchDepth]

theorem isRowDepth (x : Fin n) : depth (isRow x) = 43 := by
  simp only [isRow,depth_ex,rowDepth]

theorem rowImpl {τ i : Fin n} (p : Pf Γ (rowF v τ i y a) 24) : Pf Γ (isRow v) 72 := by
  unfold isRow
  apply Deriv.exI τ (d:=60) _ (by simp only [price,depth_ex,rowDepth]; decide)
  rw [Line.rename_ex]
  apply Deriv.exI i (d:=48) _ (by simp only [price,depth_ex,depth_rename,rowDepth]; decide)
  rw [Line.rename_ex,Line.rename_ex]
  apply Deriv.exI y (d:=36) _ (by simp only [price,depth_ex,depth_rename,rowDepth]; decide)
  rw [Line.rename_ex,Line.rename_ex,Line.rename_ex]
  apply Deriv.exI a (d:=24) _ (by simp only [price,depth_ex,depth_rename,rowDepth]; decide)
  exact p

private theorem seenRow (h : Pf Γ (matchesRow G T x y) 0) :
    Pf Γ (isRow x) 1024 := by
  refine pad (openSix h (by rw [rowMatchDepth]; decide)
    (Q:=isRow x) (by rw [isRowDepth]; decide) (e:=72) ?_) (by decide)
  intro Δ i p
  have k : price (rowMatch (up6 G) (up6 T) (up6 x) (up6 y) 5 4 3 2 1 0) ≤ K := by
    rw [price,rowMatchDepth]; decide
  exact rowImpl (p.left k)

theorem conditionDeterminate (E : EqEnv Γ) (ext : Ext Γ) (D : Determines Γ .condition T) :
    Determinate Γ .condition G T := by
  intro m Δ f i x y z L l r
  let P := matchesRow (f G) (f T) x y
  let Q := matchesRow (f G) (f T) x z
  refine pad (branch (E.map i) (P:=P) (Q:=Q) (R:=isRow x) (x:=x) (d:=2^200+55000)
    ((matchesDepth ..).le.trans (by decide)) ((matchesDepth ..).le.trans (by decide))
    (by rw [isRowDepth]; decide) l r
    (seenRow (G:=f G) (T:=f T) (y:=y) (get List.mem_cons_self))
    (seenRow (G:=f G) (T:=f T) (y:=z) (get List.mem_cons_self)) ?_) (by decide)
  let Θ := Q :: P :: Δ
  have j := comp (plusHyp Δ P) (plusHyp (P :: Δ) Q)
  have a : Pf Θ P 0 := get (.tail _ List.mem_cons_self)
  have b : Pf Θ Q 0 := get List.mem_cons_self
  refine pad (openSix (Q:=.eq y z) a (e:=2^200+54500) (by rw [rowMatchDepth]; decide)
    (of_decide_eq_true rfl) ?_) (by decide)
  intro Ξ k left
  have b' : Pf Ξ (matchesRow (up6 (f G)) (up6 (f T)) (up6 x) (up6 z)) 0 := carry k b
  refine pad (openSix (Q:=.eq (up6 y) (up6 z)) b' (e:=2^200+54000)
    (by rw [rowMatchDepth]; decide) (of_decide_eq_true rfl) ?_) (by decide)
  intro Λ u right
  have v := comp j (comp k u)
  have w := comp i v
  have s := carry v L
  rw [renLayer] at s
  exact agreeRows (E.map w) (ext.map w) (D.map w) s
    (w:=up6 (up6 y)) (w':=up6 (up6 z))
    (τ:=11) (i:=10) (y:=9) (a:=8) (j:=7) (b:=6)
    (τ':=5) (i':=4) (y':=3) (a':=2) (j':=1) (b':=0) (carry u left) right

theorem Swaps.determines (s : Swaps Γ T) : Determines Γ .condition T := by
  intro m Δ f i τ a b c
  exact (s.map i).unique (τ:=τ) (i:=a) (j:=b) (k:=c)

/-- Functionality of the condition graph, given just the matching
laws of its input table and the two registered ground laws. -/
theorem functionalCondition (s : Swaps Γ T) (ext : Ext Γ)
    (law : Order.closed n uniqueAx ∈ Γ) (h : Pf Γ (graph .condition G M T) 0) :
    Pf Γ (functional G) (2^205) :=
  functionalIf s.eq ext law h (conditionDeterminate s.eq ext s.determines)

/-- First the condition graph, then the name graph using that condition graph. -/
theorem functionalBoth {F : Fin n} (s : Swaps Γ T) (ext : Ext Γ)
    (law : Order.closed n uniqueAx ∈ Γ) (h : Pf Γ (graph .condition F M T) 0)
    (a : Pf Γ (graph .name G M F) 0) :
    Pf Γ (functional F) (2^205) ∧ Pf Γ (functional G) (2^205+3) := by
  have l := functionalCondition s ext law h
  exact ⟨l,functionalName s.eq ext law a l⟩
end Q5Bounds.Frontend.SetProof.Greatest.Permutation
end
