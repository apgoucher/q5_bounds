import Q5Bounds.Q5.Lower.Frontend.CodeRowFlagReadRegister
import Q5Bounds.Q5.Lower.Frontend.CodeRowLimitedInvertArith

/-! # Inverting the bounded product test for a marked address

Open the two occurrences of r · b + 1 starting with the quotient
register and then the multiplier register. At each opening, all prior
registers remain readable in the extended assignment. The last successor
exposes the address graph. The resulting eleven arithmetic rows contradict
a denial of the native product at the same output.
-/
noncomputable section
namespace Q5Bounds.Frontend.SetProof.Row.Rejection.Flag
open Q5Bounds.Q5.Lower
open LaverWA0 VonNeumannArithmetic
open YesMetaZFC.Logic FirstOrder
open CodeInduction DecoderArithmetic
open Source.Forcing.Arithmetic (prodF)
open Strong (Pf pad get extra carry)
open SetArithmetic (Slots rename three)
open GraphKit (depth)
open MatrixEval (Arg E)
open MatrixEval.Limited (wks top graph)
open Item1SchemaChallenge (sig)
open Item1IntrinsicQuantified (N)
open MP.Witness.Reach (Base)
open Probe.Calc (test openRegister)
open private Line.rename_prod Line.rename_ex Line.rename_and
  from Q5Bounds.Q5.Lower.Frontend.CodeLineTheory
variable {B : SortContext sig} {n m d : Nat} {Γ : List (HF.Formula n)}
  {s : Slots B [] m} {ρ : Nat → Arg B} {f : Fin m → Fin n}
  {x y z a M q D : Fin n} {k : Nat}

open Probe.Calc (openSucc openMul)
open MatrixEval.Table (plus times one)

namespace Read

theorem factor {b : E} (A : Base Γ) (reg : Reg s f ρ k a)
    (h : Pf Γ (test s.bind (Fin.cases z f) (graph (wks ρ) top (plus (times (.var k) b) one))) 0)
    (sm : depth (test s.bind (Fin.cases z f) (graph (wks ρ) top (plus (times (.var k) b) one))) ≤ 2^245)
    (body : ∀ {n'} {Δ : List (HF.Formula n')} {g : Fin n → Fin n'}, Force.extend g Γ Δ →
      ∀ {C : SortContext sig} {m'} (u : Slots C [] m') (v : Fin m' → Fin n') (τ : Nat → Arg C)
        (y w : Fin n'), (∀ {i x}, Reg s f ρ i x → Reg u v τ i (g x)) →
        Pf Δ (prodF (g a) y w) 0 → Pf Δ (successor w (g z)) 0 →
        Pf Δ (test u.bind (Fin.cases y v) (graph (wks τ) top b)) 0 →
        depth (test u.bind (Fin.cases y v) (graph (wks τ) top b)) ≤ 2^245 →
        Pf Δ .bot d) : Pf Γ .bot (d+2^229) := by
  refine pad (openSucc (a:=.bin .mul (.var k) b) (d:=d+2^226+2^227) A h sm ?_) (by omega)
  intro n' Δ g e w step mul size
  refine openMul (d:=d+2^226) (A.map e) mul size ?_
  intro n'' Θ j u x y p lhs rhs _ good
  let c := Force.comp e u
  have left := changeLeft (A.map c) ((reg.push g (g z)).push j (j w)) lhs p
  let P := prodF (j (g a)) y (j w)
  let F : Fin (m+3) → Fin n'' := Fin.cases x (Fin.cases (j w) (j ∘ Fin.cases (g z) (g ∘ f)))
  have use := body (Force.comp c (Force.addContext Θ P)) s.bind.bind.bind F
    (wks (wks (wks ρ))) y (j w) (fun r => ((r.push g (g z)).push j (j w)).push id x)
    (get List.mem_cons_self) (extra P (carry u step)) (extra P rhs) good
  exact pad (use.inlineProof left) (by omega)

end Read

theorem readValueGraph (A : Base Γ) (s : Slots B [] m) (f : Fin m → Fin n) (ρ : Nat → Arg B)
    (regA : Read.Reg s f ρ k a) (regM : Read.Reg s f ρ 4 M) (regQ : Read.Reg s f ρ 11 q)
    (t : Pf Γ (test s.bind (Fin.cases D f) (graph (wks ρ) top
      (plus (times (.var 11) (plus (times (.var 4) (plus (index k) one)) one)) one))) 0)
    (sm : depth (test s.bind (Fin.cases D f) (graph (wks ρ) top
      (plus (times (.var 11) (plus (times (.var 4) (plus (index k) one)) one)) one))) ≤ 2^245)
    (neg : Pf Γ ((value a M q D).imp .bot) 0) : Pf Γ .bot (2^231+2^229) := by
  refine pad (Read.factor (d:=601+2^229+2^227+2^229) A regQ t sm ?_) (by decide)
  intro n₁ Γ₁ g₁ e₁ B₁ m₁ s₁ f₁ ρ₁ u w keep₁ qm sw h₁ sm₁
  refine Read.factor (d:=601+2^229+2^227) (A.map e₁) (keep₁ regM) h₁ sm₁ ?_
  intro n₂ Γ₂ g₂ e₂ B₂ m₂ s₂ f₂ ρ₂ r v keep₂ ms sv h₂ sm₂
  let c := Force.comp e₁ e₂
  refine openSucc (d:=601+2^229) (A.map c) h₂ sm₂ ?_
  intro n₃ Γ₃ g₃ e₃ z sz h₃ sm₃
  let c' := Force.comp c e₃
  have ra := (keep₂ (keep₁ regA)).push g₃ (g₃ r)
  refine parseIndexShort (d:=601) (A.map c') _ _ _ ra h₃ sm₃ ?_
  intro n₄ Γ₄ g₄ e₄ o i j p t eo ei ej first middle last
  let e := Force.comp c' e₄
  have out := Read.stepMap (Force.comp e₂ (Force.comp e₃ e₄)) qm sw
  have inner := Read.stepMap (Force.comp e₃ e₄) ms sv
  have endStep : Pf Γ₄ (successor (g₄ z) (g₄ (g₃ r))) 0 := carry e₄ sz
  have answer := closeValue (A.map e) eo ei ej first middle last endStep
    inner.1 inner.2 out.1 out.2
  exact Strong.ap (Read.deny e neg) answer

end Q5Bounds.Frontend.SetProof.Row.Rejection.Flag
end
