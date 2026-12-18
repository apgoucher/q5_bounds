import Q5Bounds.Q5.Lower.Frontend.CodePositiveOpen

/-! # The local arithmetic conversion sufficient for positive calibration -/
noncomputable section
namespace Q5Bounds.Frontend.SetProof.Positive
open Q5Bounds.Q5.Lower
open LaverWA0 YesMetaZFC.Logic FirstOrder
open CutoffCompactness ScopeCalculus MoveLive
open Source (Deduction)
open CodeInduction CodeInduction.ForcedFinish
open Line (read)

abbrev rawScope : Ctx := .raw :: .raw :: Env
abbrev output : Variable rawScope Kind.raw := .there .here
abbrev limit : Variable rawScope Kind.raw := .here

/-- The outer witness is the output. The inner one is the search limit.
Each fresh numerical variable comes with a guard and an equality to
the corresponding raw witness in the hereditary quotient. -/
def matched := pair opened output limit

structure Conversion : Prop where
  out : Deduction opened (represents output) (2^256) (2^255)
  bound : Deduction opened (represents limit) (2^256) (2^255)
  matrix : Deduction matched (ReturnCheck.test request) (2^256) (2^255)

/-- A deduction of the exact arithmetic readout in the return context.
Neither the raw nor the numerical binders retain an answer hypothesis. -/
theorem Conversion.positive (c : Conversion) :
    Deduction (read (Line.searchF MatrixEval.check) (fun _ => name z) :: returned Link.kept)
      (ReturnCheck.guarded z) (2^256) (2^256-2) :=
  (discharge (assemble request output limit (by decide) (by decide)
    c.out c.bound c.matrix)).enlarge le_rfl (by decide)

end Q5Bounds.Frontend.SetProof.Positive
end
