import Q5Bounds.Q5.Lower.Frontend.CodePositiveSlots
import Q5Bounds.Q5.Lower.Frontend.CodePositiveOmega
import Q5Bounds.Q5.Lower.Frontend.CodeReject
import Q5Bounds.Q5.Lower.Frontend.CodeSetSearch

/-! # One conversion rule for both open verifier matrices

The last argument is always the original numeral. The limit and output
are represented by guarded numerals. On rejection the output register
can use the input itself. -/
noncomputable section
namespace Q5Bounds.Frontend.SetProof
open Q5Bounds.Q5.Lower
open LaverWA0 YesMetaZFC.Logic FirstOrder
open CutoffCompactness ScopeCalculus MoveLive
open CodeInduction CodeInduction.ForcedFinish
open Source (Deduction)
open Source.Forcing.Realize.Critical
open RawAccessibleNames (guard)
open RawEventualHeredity (nameEquality)
open Line (read)
open SetArithmetic (three)
open private Line.check_cost from Q5Bounds.Q5.Lower.Frontend.CodeScreenedCheck

namespace GroundMatrix

variable {F : Ctx} {Γ : Assumptions F}

structure Slot (Γ : Assumptions F) (x : Raw F) (i : Variable F Kind.num) : Prop where
  raw : Deduction Γ (guard x) 32 3
  numeric : Deduction Γ (guard (name i)) 32 3
  matchName : x = name i ∨ Deduction Γ (nameEquality x (name i)) 32 3

theorem Slot.direct {i : Variable F Kind.num}
    (h : Deduction Γ (guard (name i)) 0 0) : Slot Γ (name i) i :=
  ⟨h.enlarge (by decide) (by decide), h.enlarge (by decide) (by decide), .inl rfl⟩

theorem Slot.via {x : Raw F} {i : Variable F Kind.num}
    (g : Deduction Γ (guard x) 0 0)
    (h : Deduction Γ (guard (name i)) 32 3 ∧
      Deduction Γ (nameEquality x (name i)) 32 3) : Slot Γ x i :=
  ⟨g.enlarge (by decide) (by decide), h.1, .inr h.2⟩

def test (p : MatrixEval.P) (l n z : Variable F Kind.num) : Form F :=
  CodeReadout.plug (Uniform.table p) (CodeReadout.args (number l) (number n) (number z))

/-- The ambient context extends the verifier input, so all its laws
remain available. The proof transforms a matrix at three open slots.
There are no search quantifiers in its input or output. -/
def Rule : Prop :=
  ∀ (B : Ctx) (extra : Assumptions (B ++ base)), B.length ≤ 15 → extra.length ≤ 13 →
    ∀ (p : MatrixEval.P), Line.ScreenDepth.cost p ≤ 2^240 → Uniform.testDepth p ≤ 42 →
    ∀ (x y : Raw (B ++ base)) (l n z : Variable (B ++ base) Kind.num),
      let Δ := extra ++ Telescope.extend start B
      Slot Δ x l → Slot Δ y n → Deduction Δ (guard (name z)) 0 0 →
      Deduction Δ (read (Search.matrix p) (three x y (name z))) 0 0 →
      Deduction Δ (test p l n z) (2^254) (2^254-10)

private abbrev yes : Ctx := .num :: .num :: .raw :: .raw :: fields
private abbrev no : Ctx := [.num,.raw,.raw]

theorem Rule.positive (r : Rule) : Deduction Positive.matched
    (ReturnCheck.test Positive.request) (2^256) (2^255) := by
  have u := r yes (Positive.matched.take 13) (by decide) (by decide)
    MatrixEval.check Line.check_cost (Uniform.depth_check.le.trans (by decide))
    Positive.rawLimit Positive.rawOutput .here ReturnCheck.output Positive.original
    (.via Positive.rawLimitGuard Positive.limitRep)
    (.via Positive.rawOutputGuard Positive.outputRep) Positive.originalGuard Positive.raw
  exact u.enlarge (show 2^254 ≤ 2^256 by decide) (show 2^254-10 ≤ 2^255 by decide)

theorem Rule.negative (r : Rule) :
    Deduction Rejection.opened Rejection.query (2^254) (2^254-10) :=
  r no (Rejection.opened.take 6) (by decide) (by decide)
    MatrixEval.reject Line.ScreenDepth.total MatrixEval.reject_depth.le
    Rejection.limit (name Rejection.original) .here Rejection.original Rejection.original
    (.via Rejection.limitGuard Rejection.representative)
    (.direct Rejection.originalGuard) Rejection.originalGuard Rejection.raw

end GroundMatrix

theorem Calibration.fromOmega
    (transfer : Deduction start (read Link.Accept.transferF Fin.elim0) 16384 16384)
    (h : Deduction start (Positive.omegaSet base) (2^253) (2^253-1))
    (r : GroundMatrix.Rule) : Calibration := by
  have c := Positive.coverFromOmega h
  exact ⟨transfer,Rejection.ofCoverage c r.negative,(Positive.ofCoverage c r.positive).positive⟩

end Q5Bounds.Frontend.SetProof
end
