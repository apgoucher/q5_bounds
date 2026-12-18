import Q5Bounds.Q5.Lower.Frontend.CodeSiteNumericTrack

/-! # Transporting term witnesses and the two stack equations -/
noncomputable section
namespace Q5Bounds.Frontend.SetProof.Prepared.Comparison.Root.Proof.Scan
open Q5Bounds.Q5.Lower
open Q5Bounds.Choice.SetForcing.Certificate (tripleF)
open LaverWA0 VonNeumannArithmetic CodeInduction
open Source.Forcing.Arithmetic.Test (pairF numeralF tagged)
open Source.Forcing.Decoder (four)
open SetArithmetic (rename)
open GraphKit (depth depth_ex depth_and)
open HistoryAgreement.Graph (Ground)
open Row.Rejection.Term (tripleMap)
open Row.Rejection.Probe.Logic.Special.Alignment (index indexMap indexSize)
open Row.MP (sat satMap)
open private Line.rename_number Line.rename_num Line.rename_pair Line.rename_plus
  Line.rename_and Line.rename_ex from Q5Bounds.Q5.Lower.Frontend.CodeLineTheory
variable {n m d k j : Nat} {Γ : List (HF.Formula n)} {ρ : Fin k → Fin n}
   {U T D H σ τ x y i z a N h p b w r u v : Fin n} {good : HF.Formula 1}

namespace Truth
open Least (someIn)

theorem valueMap (g : Fin n → Fin m) :
    rename g (variableValue U T τ i v) =
    variableValue (g U) (g T) (g τ) (g i) (g v) := by
  simp only [variableValue,someIn,Line.rename_ex,Line.rename_and,Line.rename_number,tagged,Line.rename_num,Line.rename_pair,tripleMap,rename]
  rfl

theorem trackAtMap (g : Fin n → Fin m) {j k : Fin n} :
    rename g (trackAt U T σ τ i w r j k v) =
    trackAt (g U) (g T) (g σ) (g τ) (g i) (g w) (g r) (g j) (g k) (g v) := by
  simp only [trackAt,Line.rename_and,Line.rename_number,Line.rename_plus,valueMap]

theorem tracksMap (g : Fin n → Fin m) :
    rename g (Tracks U T σ τ N w r) =
    Tracks (g U) (g T) (g σ) (g τ) (g N) (g w) (g r) := by
  simp only [Tracks,each,someIn,Line.rename_ex,Line.rename_and,trackAtMap,rename]
  rfl

theorem agreementMap (g : Fin n → Fin m) :
    rename g (agreement U T D p τ z u) =
    agreement (g U) (g T) (g D) (g p) (g τ) (g z) (g u) := by
  simp only [agreement,Line.rename_and,satMap,valueMap,rename]

theorem graphCaseMap (g : Fin n → Fin m) :
    rename g (graphCase H U T D σ N w x u τ r z p h) =
    graphCase (g H) (g U) (g T) (g D) (g σ) (g N) (g w) (g x) (g u) (g τ) (g r) (g z) (g p) (g h) := by
  simp only [graphCase,Line.rename_number,Line.rename_pair,entryMap,tracksMap,agreementMap,rename]

theorem emissionMap (g : Fin n → Fin m) :
    rename g (emission H U T D σ N w x u) =
    emission (g H) (g U) (g T) (g D) (g σ) (g N) (g w) (g x) (g u) := by
  simp only [emission,each,graphCaseMap,rename]
  rfl

theorem totalMap (g : Fin n → Fin m) :
    rename g (total good U T σ N w x u) =
    total good (g U) (g T) (g σ) (g N) (g w) (g x) (g u) := by
  simp only [total,each,Line.rename_number,assignedMap,canHitMap,rename]
  rfl

theorem outputMap (g : Fin n → Fin m) :
    rename g (output good H U T D σ N w x u) =
    output good (g H) (g U) (g T) (g D) (g σ) (g N) (g w) (g x) (g u) := by
  simp only [output,Line.rename_and,Line.rename_number,totalMap,emissionMap]

theorem termClauseMap (g : Fin n → Fin m) :
    rename g (termClause good i H U T D N w x σ a) =
    termClause good (g i) (g H) (g U) (g T) (g D) (g N) (g w) (g x) (g σ) (g a) := by
  simp only [termClause,indexMap,Line.rename_number,assignedMap,someIn,Line.rename_ex,Line.rename_and,outputMap,rename]
  rfl

end Truth
end Q5Bounds.Frontend.SetProof.Prepared.Comparison.Root.Proof.Scan
end
