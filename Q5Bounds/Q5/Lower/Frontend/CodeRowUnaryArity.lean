import Q5Bounds.Q5.Lower.Frontend.CodeRowUnaryLimits30
import Q5Bounds.Q5.Lower.Frontend.CodeRowUnaryWeaken
import Q5Bounds.Q5.Lower.Frontend.CodeRowShiftTagged

/-! # The weakening scanner enforces the old free arity -/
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

private theorem reject (A : Base Γ) (test : Tester bad Γ f)
    (tag : Pf Γ (numeralF (f 5) 30) 0)
    (header : Parts Γ c (f 10) (f 6)) (child : Parts Γ a y q) (payload : Parts Γ q r (f 4))
    (no : Pf Γ ((successor c a).imp .bot) 0) : Pf Γ .bot (2^238+20000) := by
  have o := (DecoderArithmetic.Values.zero A.facts.data).enlarge
    (show AddSeed.K ≤ Strong.K by decide) le_rfl
  refine pad (takeBoth (Q:=.bot) (d:=2^238+4096+4096) o (of_decide_eq_true rfl)
    (of_decide_eq_true rfl) ?_) (by decide)
  intro Δ e nv zero
  refine test.run (z:=0) (d:=2^238+4096) e nv.arithmetic ?_
  intro m Θ g i L Z l D M B data lim
  have h := Force.comp e i
  have z : Pf Θ (numeralF (g 0) 0) 0 := by rw [numeralF]; exact carry i zero
  have t := MP.Tag.mapLit h tag
  exact Rejection.Probe.One.reject30 (A.map h) B data (MP.numMap i nv).arithmetic lim
    z t (header.map h) (child.map h) (payload.map h) (carry h no)

theorem arity (e : Force.extend f Row.Rejection.seeded Γ) (test : Tester bad Γ f)
    (tag : Pf Γ (numeralF (f 5) 30) (2^224))
    (header : Parts Γ c (f 10) (f 6)) (child : Parts Γ a y q) (payload : Parts Γ q r (f 4)) :
    Pf Γ (successor c a) (2^238+2^226) := by
  let T := numeralF (f 5) 30
  let S := successor c a
  let N := S.imp .bot
  have h := Force.comp (Force.addContext Γ T) (Force.addContext (T::Γ) N)
  have w := reject (lookupBase.map (Force.comp e h)) (test.map h)
    (get (.tail _ List.mem_cons_self)) (header.map h) (child.map h) (payload.map h)
    (get List.mem_cons_self)
  have p : Pf (T :: Γ) S (2^238+20010) :=
    w.impI.classical.enlarge (of_decide_eq_true rfl) (by decide)
  exact pad (p.inlineProof tag) (by decide)

theorem lineParts : Parts hypotheses 1 0 3 ∧ Parts hypotheses 3 2 (loc 4) ∧
    Pf hypotheses (numeralF (loc 5) 30) (2^224) := by
  have first := into (initial 1) 4
  have second := into (fork (initial 1) 4) 1
  have e := Force.addContext (opened (initial 1) 4) (atAll loc 0)
  exact ⟨(Parts.atFork (fork (initial 1) 4) 1).map e,
    (Parts.atFork (initial 1) 4).map (Force.comp second e),
    MP.Tag.mapLit (Force.comp first (Force.comp second e)) Rejection.tagAt30⟩

end Q5Bounds.Frontend.SetProof.Row.Unary.Weaken
end
