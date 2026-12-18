import Q5Bounds.Q5.Lower.Frontend.CodeSiteBuildPack

/-! # Witness requested of the chosen condition -/
noncomputable section
namespace Q5Bounds.Frontend.SetProof.Prepared.Construct
open Q5Bounds.Q5.Lower
open Q5Bounds.Choice.SetForcing.Certificate (tripleF)
open LaverWA0 VonNeumannArithmetic
open CodeInduction
open SetArithmetic (rename two three)
open GraphKit (depth depth_and depth_ex depth_rename)
open Strong (Pf K get extra carry fit room pad ap)
open DecoderLookup (termTest iffF readF stepF histF readDepth stepDepth histDepth numberDepth iffDepth)
open GuardRewrite.Lookup (table original tripleDepth originalDepth)
open HistoryAgreement.Graph (Ground)
open Row.Rejection.Term
open private Line.rename_and Line.rename_comp Line.rename_number Line.rename_ex
  from Q5Bounds.Q5.Lower.Frontend.CodeLineTheory
variable {n m d : Nat} {Γ : List (HF.Formula n)} {Δ : List (HF.Formula m)}
  {f : Fin n → Fin m} {U L T i s x : Fin n} {p : HF.Formula n}
variable {G : HF.Formula 1}

def bare (G : HF.Formula 1) : HF.Formula 0 := ex (andF Line.regionF G)

theorem bareSize (sm : depth G ≤ 2^245) : depth (bare G) ≤ 2^246 := by
  have p := Line.region_depth
  rw [bare,depth_ex,depth_and]
  omega

def good (G : HF.Formula 1) (U : Fin n) :=
  andF (rename (fun _ => U) Line.regionF) (rename (fun _ => U) G)

theorem openBare :
    Order.closed n (bare G) = ex (good G 0) := by
  rw [Order.closed,bare,Line.rename_ex,Line.rename_and,good]
  have e : (Fin.cases 0 (Fin.succ ∘ (Fin.elim0 : Fin 0 → Fin n))) =
      (fun _ : Fin 1 => (0 : Fin (n+1))) := funext (Fin.cases rfl fun i => i.elim0)
  rw [e]

end Q5Bounds.Frontend.SetProof.Prepared.Construct
end
