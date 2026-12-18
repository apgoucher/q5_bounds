import Q5Bounds.Q5.Lower.Frontend.CodeRowLogicSpecialDiv

/-! # Multiplying by a new modulus preserves every other table bit -/
noncomputable section
namespace Q5Bounds.Frontend.SetProof.Row.Rejection.Probe.Logic.Finite
open Q5Bounds.Q5.Lower
open LaverWA0 VonNeumannArithmetic
open CodeInduction DecoderArithmetic
open MP.Witness.Reach (Base)
open MP.Witness.Reach.Pure
open SetArithmetic (rename two three)
open GraphKit (depth depth_and depth_ex depth_rename)
open AddSeed (Pf pad get ap extra)
open Values (fit room carry)
open Source.Forcing.Arithmetic (prodF)
open private Line.rename_ex Line.rename_and Line.rename_comp Line.rename_number
  from Q5Bounds.Q5.Lower.Frontend.CodeLineTheory
variable {n m d e : Nat} {Γ : List (HF.Formula n)} {Δ : List (HF.Formula m)}
    {f : Fin n → Fin m} {p q : HF.Formula n}
    {D B M T l i j x y z a b r s u v w k : Fin n}

private theorem oneWay (A : Base Γ) (m : Mod Γ M i s z D) (b : Mod Γ M j a u B)
    (h : Pf Γ (Common l M) 0) (nl : Pf Γ (number l) 512)
    (jl : Pf Γ (.mem j l) 0) (sq : depth q ≤ 200)
    (body : ∀ {m : Nat} {Δ : List (HF.Formula m)} {g : Fin n → Fin m},
      Force.extend g Γ Δ → ∀ t y, Pf Δ (prodF (g M) t y) 0 → Pf Δ (Div t (g M)) (2^227) →
        Pf Δ (plus (g D) y (g B)) 0 → Pf Δ (rename g q) (2^232)) :
    Pf (.mem i j :: Γ) q (2^232 + 2^228) := by
  let e := Force.addContext Γ (HF.Formula.mem i j)
  refine gap (A.map e) (m.map e) (b.map e) (get List.mem_cons_self)
    (extra _ jl) (extra _ nl) sq ?_
  intro n Δ f k d t y nd dd st prod sum
  have c := carry (Force.comp e k) h
  rw [Common.map] at c
  have div := Common.hit c nd dd st
  exact body (Force.comp e k) t y prod (pad div (by decide)) sum

theorem pull (A : Base Γ) (m : Mod Γ M i s z D) (b : Mod Γ M j a u B)
    (h : Pf Γ (Common l M) 0) (nl : Pf Γ (number l) 512)
    (nv : Pf Γ (number v) 512) (bv : Pf Γ (prodF B v w) 0)
    (il : Pf Γ (.mem i l) 0) (jl : Pf Γ (.mem j l) 0)
    (ne : Pf Γ ((HF.Formula.eq i j).imp .bot) 0) (hit : Pf Γ (Div D w) 0) :
    Pf Γ (Div D v) (2^232+2^229) := by
  refine pad (divOpen (e:=2^232+2^228+128) hit ((divSizeSmall ..).trans (by decide)) ?_) (by decide)
  intro n Δ f k x nx dx
  rw [divRename]
  have F := A.map k
  have m' := m.map k
  have b' := b.map k
  let N := (HF.Formula.mem (f i) (f j)).imp .bot
  have tr := MP.Witness.Reach.Grow.trichotomy F m'.ni b'.ni
  have jlt := ap (ap (extra N tr) (get (d:=0) List.mem_cons_self)) (extra N (carry k ne))
  have cases : Pf Δ (orF (.mem (f i) (f j)) (.mem (f j) (f i))) (2^227+3) :=
    jlt.impI.enlarge (of_decide_eq_true rfl) (by decide)
  have c := carry k h
  rw [Common.map] at c
  have bv' := Unpair.prodMap k bv
  have nv' := Values.num k nv
  have up := oneWay F m' b' c (Values.num k nl) (carry k jl) (divSizeSmall (f D) (f v)) (by
    intro n' Δ' g i t y prod div sum
    rw [divRename]
    exact cross (F.map i) (m'.map i) (pad (Values.num i nx) (by decide)) (Values.num i nv')
      (Unpair.prodMap i dx) (Unpair.prodMap i bv') prod div (.inl sum))
  have down := oneWay F b' m' c (Values.num k nl) (carry k il) (divSizeSmall (f D) (f v)) (by
    intro n' Δ' g i t y prod div sum
    rw [divRename]
    exact cross (F.map i) (m'.map i) (pad (Values.num i nx) (by decide)) (Values.num i nv')
      (Unpair.prodMap i dx) (Unpair.prodMap i bv') prod div (.inr sum))
  exact pad (Unpair.splitAt cases up down (of_decide_eq_true rfl) (of_decide_eq_true rfl)
    (divSizeSmall ..)) (by decide)

end Q5Bounds.Frontend.SetProof.Row.Rejection.Probe.Logic.Finite
end
