import Q5Bounds.Q5.Lower.Frontend.CodeRowUnaryInputs
import Q5Bounds.Q5.Lower.Frontend.CodeRowShiftRead
import Q5Bounds.Q5.Lower.Frontend.CodeRowUnaryNumbers
import Q5Bounds.Q5.Lower.Frontend.CodeRowUnaryReport

/-! # Reading the three unary tests at the actual line -/
noncomputable section
namespace Q5Bounds.Frontend.SetProof.Row.Unary
open Q5Bounds.Q5.Lower
open LaverWA0
open MP.Witness (fork into)
open Recognize (site)
open Row.Rejection (funding additional tableOf registered)
open Rejection.Probe (Tester)
open Rejection.Probe.Logic (Paid)
open private renameId from Q5Bounds.Q5.Lower.Frontend.CodeSetBlock

open Strong (Pf get pad carry)
open MP (sat satDepth)
open Source.Forcing.Arithmetic.Test (numeralF)
open private Line.rename_num from Q5Bounds.Q5.Lower.Frontend.CodeLineTheory

namespace Weaken

def Rows : Prop :=
  ∀ Δ, Force.extend id hypotheses Δ → Force.extend loc Rejection.seeded Δ → Paid Δ additional →
    Tester MatrixEval.RejectPath.Unary.bad Δ loc →
    AtZero Δ (loc (site 2)) (loc (site 4)) (loc (site 3)) 1 0 (loc 10)

theorem Rows.read (p : Rows) : FromAll (opened (initial 1) 4) (shifted id) 0 := by
  refine fromRows ?_
  intro Δ e test
  have i := Force.comp toRow e
  intro m Θ f j
  exact p Δ e i (fees.map e) test j

end Weaken

namespace Subst
abbrev loc : Fin 17 → Fin 23 := shifted subMap
abbrev hypotheses := atAll loc 0 :: opened substitution 0
abbrev tag := numeralF (loc 5) 31

theorem here : Force.extend loc (initial 0) hypotheses := by
  have e := Force.comp (into (initial 0) 4) (into substitution 0)
  have i := Force.comp e (into (fork substitution 0) 1)
  have v := Force.comp i (Force.addContext (opened substitution 0) (atAll loc 0))
  exact v

theorem toRow : Force.extend loc Rejection.seeded hypotheses :=
  by
    have i := Force.comp (seed 0) here
    exact i

theorem fees : Paid hypotheses additional := funding.map (Force.comp (start 0) here)

theorem label : Pf hypotheses tag (2^224) := by
  have e := carry here Rejection.tagAt31
  rw [Line.rename_num] at e
  exact e

def Rows : Prop :=
  ∀ Δ, Force.extend id hypotheses Δ → Force.extend loc Rejection.seeded Δ →
    Paid Δ additional → Tester MatrixEval.RejectPath.Unary.bad Δ loc → Pf Δ tag 0 →
    Pf Δ (reassign (loc (site 2)) (loc (site 3)) (loc 8) 0 (loc 10) (loc 9)) (2^241)

theorem Rows.read (p : Rows) : FromAll (opened substitution 0) (shifted subMap) 0 := by
  have old : Pf hypotheses (every (loc (site 2)) (loc (site 3)) (loc 8) 0) 0 := by
    have h : Pf hypotheses (atAll loc 0) 0 := get List.mem_cons_self
    rw [atAll,Children.answer,MP.satAt] at h
    exact h
  unfold FromAll
  rw [conclusion,Children.answer,MP.satAt]
  refine pad (Rejection.Probe.TestLaw.withUnary (d:=2^242)
    (q:=sat (loc (site 2)) (loc (site 3)) (loc 10) (loc 9)) toRow
    (by rw [satDepth]; decide) ?_) (by decide)
  intro Δ e test
  have ext := Force.addContext Δ tag
  have u : Force.extend id hypotheses (tag :: Δ) := Force.comp e ext
  have i := Force.comp toRow u
  have a := p _ u i (fees.map u) (test.map ext) (get List.mem_cons_self)
  have h := carry u old
  have l := carry e label
  rw [renameId] at h l
  exact pad ((useAssignment h a).inlineProof l) (by decide)
end Subst

structure Comparisons : Prop where
  generalize : Generalization.Rows
  weaken : Weaken.Rows
  substitute : Subst.Rows

theorem Comparisons.transfers (p : Comparisons) : Transfers :=
  ⟨p.generalize.checked,p.weaken.read,p.substitute.read⟩

end Q5Bounds.Frontend.SetProof.Row.Unary
end
