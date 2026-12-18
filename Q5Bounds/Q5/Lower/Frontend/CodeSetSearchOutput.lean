import Q5Bounds.Q5.Lower.Frontend.CodeSetSearchData
import Q5Bounds.Q5.Lower.Frontend.CodeSetSearchDepth
import Q5Bounds.Q5.Lower.Frontend.CodeSetSearchRename

/-! # A priced derivation of the numerical readout from two uniform principles -/
namespace Q5Bounds.Frontend.SetProof.Search
open Q5Bounds.Q5.Lower
open LaverWA0
open VonNeumannArithmetic (number)
open SetArithmetic (rename three three_map)
open Source.Forcing (Decoder)
open Q5Bounds.Choice.SetForcing
open private CodeInduction.Line.rename_comp CodeInduction.Line.rename_number
  from Q5Bounds.Q5.Lower.Frontend.CodeLineTheory

variable {n r : Nat} {Δ : List (HF.Formula 12)} {Ω : List (HF.Formula 1)}
  {u : HF.Formula 3}

private theorem mapImp (σ : Fin n → Fin r) (p q : HF.Formula n) :
    rename σ (.imp p q) = .imp (rename σ p) (rename σ q) := rfl

private theorem mapMem (σ : Fin n → Fin r) (i j : Fin n) :
    rename σ (.mem i j) = .mem (σ i) (σ j) := rfl

private theorem obtainNumbers
    (h : Deriv Δ (rename fiveSlots (extractBody u)) (2^256) 10)
    (o : Deriv Δ ordered (2^256) 24)
    (v : Deriv Δ (.mem 0 1) 0 0) (live : Deriv Δ (.mem 4 3) (2^256) 72)
    (c : Deriv Δ input (2^256) 48)
    (z : Deriv Δ (number 11) 0 0) (p : Deriv Δ (forced u) 0 0) :
    Deriv Δ (rename orderSlots (bothNat (checked u))) (2^256) 76 := by
  simp only [extractBody,mapImp,mapMem,CodeInduction.Line.rename_comp,
    CodeInduction.Line.rename_number,three_map,Atomic.mapFive,Decoder.four_map] at h
  exact ((((((h.mp o).mp v).mp live).mp c).mp z).mp p).enlarge (by decide) (by decide)

private theorem reflectNumbers
    (h : Deriv Δ (rename orderSlots (reflectBody u)) (2^256) 6)
    (o : Deriv Δ ordered (2^256) 24)
    (z : Deriv Δ (number 11) 0 0) :
    Deriv Δ (rename orderSlots
      (pointwise (checked u) (rename (three 0 1 5) u))) (2^256) 76 := by
  simp only [reflectBody,mapImp,CodeInduction.Line.rename_comp,
    CodeInduction.Line.rename_number,three_map] at h
  exact ((h.mp o).mp z).enlarge (by decide) (by decide)

/-- The first principle provides ground witnesses but leaves the matrix
under forcing. The second is used on those same witnesses. -/
theorem outputAt (extract : extractF (matrix MatrixEval.check) ∈ Ω)
    (reflect : reflectF MatrixEval.check ∈ Ω) :
    Deriv (returning ++ raised Ω) outputF (2^256) 343 := by
  obtain ⟨o,c,live⟩ := data Ω
  have a := fiveAt (p := extractBody (matrix MatrixEval.check)) extract
    (extractDepth matrixBound)
  have b := threeAt (p := reflectBody (matrix MatrixEval.check)) reflect
    (reflectDepth matrixBound)
  have src := obtainNumbers a o (valid Ω) live c (numeric Ω) (positive Ω)
  have law := reflectNumbers b o (numeric Ω)
  exact atInput law src (checkedPrice matrixBound) (matrixPrice matrixBound)

theorem output (extract : extractF (matrix MatrixEval.check) ∈ Ω)
    (reflect : reflectF MatrixEval.check ∈ Ω) :
    Deriv (returning ++ raised Ω) outputF (2^256) (2^254) :=
  (outputAt extract reflect).enlarge le_rfl (by decide)

end Q5Bounds.Frontend.SetProof.Search
