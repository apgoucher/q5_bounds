import Q5Bounds.Q5.Lower.Frontend.CodeRowMPSplit

/-! # Links to the premise of a unary rule

Tags 29 and 30 use the payload itself. Tag 31 first unpairs the payload,
then takes the right component. Both use the same compiled parent shape.
-/
noncomputable section
namespace Q5Bounds.Frontend.SetProof.Row.Unary
open Q5Bounds.Q5.Lower
open LaverWA0 VonNeumannArithmetic
open CodeInduction
open Source.Forcing Source.Forcing.Arithmetic.Test
open SetArithmetic (two)
open GraphKit (depth depth_rename)
open Strong (Pf pad fit)
open DecoderArithmetic (Build done Trace choose)
open Definable (Formula edge pairAt follows)
open Recognize (shape)
open MP.Witness (link linkSmall)
open private MP.Witness.left MP.Witness.right from Q5Bounds.Q5.Lower.Frontend.CodeRowMPSplit

variable {n j : Nat} {Γ : List (HF.Formula n)} {h k v t z l r y : Fin n}

private theorem emit (nh : Pf Γ (number h) 96) (nk : Pf Γ (number k) 96)
    (nv : Pf Γ (number v) 96) (s : Pf Γ (shape t h k v) 96)
    (proof : Build Γ ((edge 1 0 4).compile
      (Fin.cases v (Fin.cases k (Fin.cases h (two t y))))) Strong.K 718) : Pf Γ (link t y) 1500 := by
  let σ := two t y
  let η : Fin 3 → Fin n := Fin.cases h σ
  let τ : Fin 4 → Fin n := Fin.cases k η
  have u : Build Γ (link t y) Strong.K 850 := by
    unfold link pairAt follows
    refine choose (e:=814) σ nh
      (choose (e:=778) η nk (choose (e:=742) τ nv ?_))
    rw [Formula.compile]
    exact (done s).and proof
  exact pad (u (fit ((linkSmall t y).trans (by decide)))) (by decide)

private theorem small {m : Nat} {p : Formula m} {ρ : Fin m → Fin n}
    (h : depth (p.compile (id : Fin m → Fin m)) ≤ 2000) : depth (p.compile ρ) ≤ 2000 := by
  have t := depth_rename ρ (p.compile (id : Fin m → Fin m))
  rw [Children.renameFormula,Function.comp_id] at t
  exact t.le.trans h

theorem direct (E : Order.EqEnv Γ) (nh : Pf Γ (number h) 96) (nk : Pf Γ (number k) 96)
    (nv : Pf Γ (number v) 96) (s : Pf Γ (shape t h k v) 96) (m : Pf Γ (.eq z k) 5)
    (f : Pf Γ (numeralF z j) 512) (i : j = 29 ∨ j = 30) : Pf Γ (link t v) 1500 := by
  let σ : Fin 5 → Fin n := Fin.cases v (Fin.cases k (Fin.cases h (two t v)))
  have tag : Trace Γ σ Strong.K 512 (.var 1) z := .var 1 (pad m (by decide))
  have lit : Trace Γ σ Strong.K 512 (.lit j) z := .lit j f
  have test : Build Γ
      ((Formula.or (.eq (.var 1) (.lit 29)) (.eq (.var 1) (.lit 30))).compile σ)
      Strong.K 561 := by
    rw [Formula.compile]
    rcases i with rfl | rfl
    · exact MP.Witness.left (tag.equal lit) (small (by decide +kernel))
    exact fun sm => pad (MP.Witness.right (tag.equal lit) sm) (by decide)
  have a := pad (Order.AtRank.refl (k:=Strong.K) (by decide) E v) (show 2 ≤ 512 by decide)
  have p : Trace Γ σ Strong.K 512 (.var 0) v := .var 0 a
  have q : Trace Γ σ Strong.K 512 (.var 4) v := .var 4 a
  apply emit nh nk nv s
  unfold edge
  rw [Formula.compile]
  intro sm
  refine pad (MP.Witness.left (d:=585) ?_ ?_ sm) ?_
  · rw [Formula.compile]
    exact test.and (p.equal q)
  · exact small (by decide +kernel)
  · decide

theorem nested (E : Order.EqEnv Γ) (nh : Pf Γ (number h) 96) (nk : Pf Γ (number k) 96)
    (nv : Pf Γ (number v) 96) (s : Pf Γ (shape t h k v) 96) (m : Pf Γ (.eq z k) 5)
    (f : Pf Γ (numeralF z 31) 512) (a : Pf Γ (number l) 24) (b : Pf Γ (number r) 48)
    (p : Pf Γ (pairF l r v) 48) : Pf Γ (link t r) 1500 := by
  let σ : Fin 5 → Fin n := Fin.cases v (Fin.cases k (Fin.cases h (two t r)))
  let η : Fin 6 → Fin n := Fin.cases l σ
  let ρ : Fin 7 → Fin n := Fin.cases r η
  have refl (x : Fin n) : Pf Γ (.eq x x) 512 := pad (Order.AtRank.refl (by decide) E x) (by decide)
  have value : Trace Γ ρ Strong.K 512 (.var 2) v := .var 2 (refl v)
  have pair : Trace Γ ρ Strong.K 512 (.pair (.var 1) (.var 0)) v :=
    .pair (.var 1 (refl l)) (.var 0 (refl r)) (pad p (by decide))
  have tag : Trace Γ ρ Strong.K 512 (.var 3) z := .var 3 (pad m (by decide))
  have lit : Trace Γ ρ Strong.K 512 (.lit 31) z := .lit 31 f
  have part : Trace Γ ρ Strong.K 512 (.var 0) r := .var 0 (refl r)
  have goal : Trace Γ ρ Strong.K 512 (.var 6) r := .var 6 (refl r)
  apply emit nh nk nv s
  unfold edge
  rw [Formula.compile]
  refine MP.Witness.right (choose (e:=680) σ a (choose (e:=644) η b ?_))
  rw [Formula.compile]
  exact (value.equal pair).and (MP.Witness.right ((tag.equal lit).and (part.equal goal)))

end Q5Bounds.Frontend.SetProof.Row.Unary
end
