import Q5Bounds.Q5.Lower.Frontend.CodeRowUnaryChecks
import Q5Bounds.Q5.Lower.Frontend.CodeRowUnarySuccessor29
import Q5Bounds.Q5.Lower.Frontend.CodeRowUnaryCounter

/-! # Generalization at the actual arity and formula codes

The substitution register and the comparison depth can both use
the same zero. The search can then ask for an arbitrary upper bound
on the comparison table. This bound is unrelated to the depth.
-/
noncomputable section
namespace Q5Bounds.Frontend.SetProof.Row.Unary.Generalization
open Q5Bounds.Q5.Lower
open LaverWA0 VonNeumannArithmetic
open CodeInduction
open Source.Forcing.Arithmetic.Test (pairF numeralF)
open MP.Witness (fork into)
open MP.Witness.Mismatch (indexMap short)
open Recognize (site)
open Row.Rejection (decoderHeader rootNum lookupBase additional)
open Rejection.Probe (Tester Parts Bounded LineData One.slots One.stage)
open Rejection.Probe.Logic (Paid)
open Rejection.Probe.One (sendSmall checked29 successor29)
open Rejection.Probe.One.Counter (Missing zeroLess)
open SetArithmetic (rename)
open Strong (Pf get carry pad extra fit room)
open GraphKit (depth depth_and)
open Alignment (scanned scannedSize scannedMap)
open private Line.rename_num from Q5Bounds.Q5.Lower.Frontend.CodeLineTheory
open private toRow from Q5Bounds.Q5.Lower.Frontend.CodeRowUnaryGeneralize
variable {n m : Nat} {Γ : List (HF.Formula n)} {Δ : List (HF.Formula m)}
    {f : Fin 23 → Fin n} {c v s : Fin n} {g : Fin n → Fin m}

structure Data (Γ : List (HF.Formula n)) (f : Fin 23 → Fin n) (c v : Fin n) : Prop where
  ctx : Force.extend f parsed Γ
  check : Tester MatrixEval.RejectPath.Unary.bad Γ (f ∘ packet)
  tag : Pf Γ (numeralF (f (packet 5)) 29) 0
  num : Pf Γ (number v) 0
  zero : Pf Γ (empty v) 0
  header : Parts Γ c (f (packet 10)) (f (packet 6))

theorem Data.map (t : Data Γ f c v) (e : Force.extend g Γ Δ) : Data Δ (g ∘ f) (g c) (g v) := by
  have a := carry e t.tag
  rw [Line.rename_num] at a
  exact ⟨Force.comp t.ctx e,t.check.map e,a,MP.numMap e t.num,carry e t.zero,t.header.map e⟩

theorem Data.seed (t : Data Γ f c v) : Force.extend (f ∘ packet) Rejection.seeded Γ :=
  Force.comp (Force.comp toRow (into hypotheses (loc 10))) t.ctx

theorem Data.parts (t : Data Γ f c v) :
    Parts Γ (f 1) (f 0) (f (packet 10)) ∧
    Parts Γ (f 5) (f 4) (f (packet 4)) ∧ Parts Γ (f 3) (f 2) (f 5) := by
  let e := Force.comp (into hypotheses (loc 10)) t.ctx
  let i := Force.comp (Force.addContext (opened (initial 2) 4) (atAll loc 0)) e
  let j := Force.comp (into (fork (initial 2) 4) 1) i
  exact ⟨(Parts.atFork hypotheses (loc 10)).map t.ctx,
    (Parts.atFork (initial 2) 4).map j, (Parts.atFork (fork (initial 2) 4) 1).map i⟩

theorem Data.arity (t : Data Γ f c v) : Pf Γ (successor c (f 3)) (2^238+8210) :=
  successor29 (lookupBase.map t.seed) t.check t.tag t.num t.zero
    t.header t.parts.1 t.parts.2.1 t.parts.2.2

abbrev missing29 (Γ : List (HF.Formula n)) (f : Fin 23 → Fin n) (c v s : Fin n) :=
  Missing Γ (f ∘ packet) c (f 3) v (f 2) (f 0) (f 1) (f 4) s

theorem refute29 (t : Data Γ f c v) (ns : AddSeed.Pf Γ (number s) 0)
    (miss : missing29 Γ f c v s) : Pf Γ .bot (2^238+4096+4096) := by
  refine t.check.refute ns ?_
  intro m Δ g e L Z l D M B line bound
  have w := t.map e
  have A := lookupBase.map w.seed
  have small := zeroLess A (DecoderArithmetic.Values.num e ns) w.zero.arithmetic B.nl bound
  have z : Pf Δ (numeralF (g v) 0) 0 := by rw [numeralF]; exact w.zero
  have pair := checked29 (Z:=Z) (l:=l) (D:=D) (M:=M) A B line w.tag w.num.arithmetic
    z small w.header w.parts.1 w.parts.2.1 w.parts.2.2
  exact sendSmall pair.1 pair.2 (miss e A L Z l D M B bound)

end Q5Bounds.Frontend.SetProof.Row.Unary.Generalization
end
