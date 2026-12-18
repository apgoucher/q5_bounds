import Q5Bounds.Q5.Lower.Frontend.CodeRowMPReachGap
import Q5Bounds.Q5.Lower.Frontend.CodeRowMPReachModulus
import Q5Bounds.Q5.Lower.Frontend.CodeRowMPReachDiv
import Q5Bounds.Q5.Lower.Frontend.CodeRowMPReachGrowth

/-! # Cancelling a factor belonging to a different address

Compare the two indices. Their order decides which modulus is a sum,
but the divisor and the factor to be removed stay in their original order.
-/

noncomputable section
namespace Q5Bounds.Frontend.SetProof.Row.MP.Witness.Reach.Pure
open Q5Bounds.Q5.Lower
open LaverWA0 VonNeumannArithmetic
open CodeInduction DecoderArithmetic
open AddSeed (Pf get ap extra pad)
open Source.Forcing.Arithmetic (prodF)
open SetArithmetic (rename)
open Values (carry)
open GraphKit (depth)
open private DecoderArithmetic.Path.multipleMap from Q5Bounds.Q5.Lower.Frontend.CodeDecoderReachOpen

def Cross := ∀ {n : Nat} {Γ : List (HF.Formula n)} {M i s z D B v w x t y : Fin n},
  Base Γ → Mod Γ M i s z D → Pf Γ (number x) 512 → Pf Γ (number v) 512 →
    Pf Γ (prodF D x w) 0 → Pf Γ (prodF B v w) 0 → Pf Γ (prodF M t y) 0 →
    Pf Γ (Div t M) (2^227) → (Pf Γ (plus D y B) 0 ∨ Pf Γ (plus B y D) 0) →
    Pf Γ (Div D v) (2^232)

variable {n : Nat} {Γ : List (HF.Formula n)} {M i s z D B v w x t y j a u l : Fin n}

/-- Apply the bounded multiple test to the predecessor of the difference. -/
private theorem gapDiv {Q : HF.Formula n} (A : Base Γ) (m : Mod Γ M i s z D)
    (b : Mod Γ M j a u B) (multi : Pf Γ (DecoderArithmetic.Path.multiple l M) 0)
    (nl : Pf Γ (number l) 512) (jl : Pf Γ (.mem j l) (2^227)) (size : depth Q ≤ 200)
    (body : ∀ {n'} {Δ : List (HF.Formula n')} {f : Fin n → Fin n'}, Force.extend f Γ Δ →
      ∀ t y, Pf Δ (prodF (f M) t y) 0 → Pf Δ (Div t (f M)) (2^227) →
        Pf Δ (plus (f D) y (f B)) 0 → Pf Δ (rename f Q) (2^232)) :
    Pf (.mem i j :: Γ) Q (2^227+(2^232+2^228)) := by
  let P := HF.Formula.mem i j
  let R := HF.Formula.mem j l
  let e := Force.comp (Force.addContext Γ P) (Force.addContext (P :: Γ) R)
  refine Deriv.inlineProof (v:=R) ?_ (extra P jl)
  refine gap (A.map e) (m.map e) (b.map e) (get (.tail _ List.mem_cons_self))
    (get List.mem_cons_self) (Values.num e nl) size ?_
  intro n' Δ f k d t y nd dd st prod plus
  have mult := carry (Force.comp e k) multi
  rw [DecoderArithmetic.Path.multipleMap] at mult
  have div := common ((A.map e).map k) mult nd dd (pad st (by decide))
  exact body (Force.comp e k) t y prod div plus

theorem other (C : Cross) (A : Base Γ) (m : Mod Γ M i s z D) (b : Mod Γ M j a u B)
    (multi : Pf Γ (DecoderArithmetic.Path.multiple l M) 0) (nl : Pf Γ (number l) 512)
    (nx : Pf Γ (number x) 512) (nv : Pf Γ (number v) 512)
    (dx : Pf Γ (prodF D x w) 0) (bv : Pf Γ (prodF B v w) 0)
    (il : Pf Γ (.mem i l) (2^227)) (jl : Pf Γ (.mem j l) (2^227))
    (ne : Pf Γ ((HF.Formula.eq i j).imp .bot) (2^227)) :
    Pf Γ (Div D v) (2^232+2^231) := by
  let N := (HF.Formula.mem i j).imp .bot
  have tr := Grow.trichotomy A m.ni b.ni
  have jlt := ap (ap (extra N tr) (get (d:=0) List.mem_cons_self)) (extra N ne)
  have cases : Pf Γ (orF (.mem i j) (.mem j i)) (2^227+3) :=
    jlt.impI.enlarge (of_decide_eq_true rfl) (by decide)
  have up := gapDiv A m b multi nl jl (divSizeSmall D v) (by
    intro n' Δ f k t y prod div sum
    rw [divRename]
    exact C (A.map k) (m.map k) (Values.num k nx) (Values.num k nv)
      (Unpair.prodMap k dx) (Unpair.prodMap k bv) prod div (.inl sum))
  have down := gapDiv A b m multi nl il (divSizeSmall D v) (by
    intro n' Δ f k t y prod div sum
    rw [divRename]
    exact C (A.map k) (m.map k) (Values.num k nx) (Values.num k nv)
      (Unpair.prodMap k dx) (Unpair.prodMap k bv) prod div (.inr sum))
  exact pad (Unpair.splitAt cases up down (of_decide_eq_true rfl) (of_decide_eq_true rfl)
    (divSizeSmall D v)) (by decide)

end Q5Bounds.Frontend.SetProof.Row.MP.Witness.Reach.Pure
end
