import Q5Bounds.Q5.Lower.Frontend.CodeRowUnaryWeakenOpen
import Q5Bounds.Q5.Lower.Frontend.CodeRowUnaryCounter

/-! # All fields of the weakening test, at a single line -/
noncomputable section
namespace Q5Bounds.Frontend.SetProof.Row.Unary.Weaken
open Q5Bounds.Q5.Lower
open LaverWA0 VonNeumannArithmetic
open CodeInduction
open SetArithmetic (rename)
open Source.Forcing.Arithmetic.Test (numeralF)
open GraphKit (depth depth_and)
open Strong (Pf pad get carry fit ap extra)
open MP.Witness.Reach (Base)
open MP.Witness (into fork)
open Rejection.Probe (Parts Tester)
open Row.Rejection (lookupBase rootNum)
open MatrixEval.RejectPath.Unary (bad)
open Alignment (takeBoth)
open private Line.rename_num from Q5Bounds.Q5.Lower.Frontend.CodeLineTheory

variable {n m d : Nat} {Γ : List (HF.Formula n)} {Δ : List (HF.Formula m)}
  {f : Fin 17 → Fin n} {g : Fin 21 → Fin n} {c a q r y : Fin n}
  {Q : HF.Formula n}

open Rejection.Probe.One (sendSmall select30 limits30)
open Rejection.Probe.One.Counter (Missing zeroLess)

variable {z s : Fin n} {k : Fin n → Fin m}

structure Data (Γ : List (HF.Formula n)) (g : Fin 21 → Fin n) (c z : Fin n) : Prop where
  ctx : Force.extend g hypotheses Γ
  check : Tester bad Γ (g ∘ loc)
  tag : Pf Γ (numeralF (g (loc 5)) 30) 0
  header : Parts Γ c (g (loc 10)) (g (loc 6))
  step : Pf Γ (successor c (g 1)) 0
  nz : Pf Γ (number z) 0
  zero : Pf Γ (empty z) 0

theorem Data.map (t : Data Γ g c z) (e : Force.extend k Γ Δ) :
    Data Δ (k ∘ g) (k c) (k z) :=
  ⟨Force.comp t.ctx e,t.check.map e,MP.Tag.mapLit (f:=k) e t.tag,t.header.map e,
    carry e t.step,MP.numMap e t.nz,carry e t.zero⟩

theorem Data.seed (t : Data Γ g c z) : Force.extend (g ∘ loc) Rejection.seeded Γ :=
  Force.comp toRow t.ctx

theorem Data.parts (t : Data Γ g c z) :
    Parts Γ (g 1) (g 0) (g 3) ∧ Parts Γ (g 3) (g 2) (g (loc 4)) :=
  ⟨lineParts.1.map t.ctx,lineParts.2.1.map t.ctx⟩

abbrev missing30 (Γ : List (HF.Formula n)) (g : Fin 21 → Fin n) (c z s : Fin n) :=
  Missing Γ (g ∘ loc) c c z (g (loc 10)) (g 0) (g 1) (g 2) s

theorem refute30 (t : Data Γ g c z) (ns : AddSeed.Pf Γ (number s) 0)
    (miss : missing30 Γ g c z s) : Pf Γ .bot (2^238+4096+4096) := by
  refine t.check.refute ns ?_
  intro m Δ k e L Z l D M B line bound
  have w := t.map e
  have A := lookupBase.map w.seed
  have small := zeroLess A (DecoderArithmetic.Values.num e ns) w.zero.arithmetic B.nl bound
  have zero : Pf Δ (numeralF (k z) 0) 0 := by rw [numeralF]; exact w.zero
  have lim := limits30 A B line w.nz.arithmetic small w.header w.parts.1 w.parts.2
  exact sendSmall lim
    (select30 A line.head line.label line.payload w.tag w.nz.arithmetic zero w.header
      w.parts.1 w.parts.2) (miss e A L Z l D M B bound)

end Q5Bounds.Frontend.SetProof.Row.Unary.Weaken
end
