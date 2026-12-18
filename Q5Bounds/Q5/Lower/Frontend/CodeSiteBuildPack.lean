import Q5Bounds.Q5.Lower.Frontend.CodeSiteBuildContext
import Q5Bounds.Q5.Lower.Frontend.CodeRowTrailProof
import Q5Bounds.Q5.Lower.Frontend.CodeSiteBuildTerms

/-! # Assembling all three witnesses in the order of the decoder book

The choices were U, T and D. Existential introduction reverses and
permutes these witnesses so that the table has the original slot order.
-/
noncomputable section
namespace Q5Bounds.Frontend.SetProof.Prepared.Construct
open Q5Bounds.Q5.Lower
open LaverWA0 VonNeumannArithmetic
open CodeInduction
open SetArithmetic (rename two three)
open GraphKit (depth depth_and depth_ex depth_rename)
open Strong (Pf K get extra carry fit room pad ap)
open DecoderLookup (record diagramTest recordDepth entryDepth orderedDepth numberDepth atomTest)
open HistoryAgreement.Graph (Ground)
open Search.Reflection.Operation.Forward.Joint (insertAt)
open private Line.rename_or from Q5Bounds.Q5.Lower.Frontend.CodeLineTheory
open private Line.rename_and Line.rename_comp Line.rename_number Line.rename_ex
  from Q5Bounds.Q5.Lower.Frontend.CodeLineTheory
variable {n m d : Nat} {Γ : List (HF.Formula n)} {Δ : List (HF.Formula m)}
  {f : Fin n → Fin m} {U D T r i j s t X v w : Fin n} {p : HF.Formula n}
open Row.MP.Witness.Reach (Base)
open Row.Rejection.Trail (Fits done)
open DecoderLookup (iffF iffDepth)
open HistoryAgreement.Graph (mapIff)
open private Line.diagram_depth from Q5Bounds.Q5.Lower.Frontend.CodeLineDepth
open private Prepared.recordsSize Prepared.tablesSize
  from Q5Bounds.Q5.Lower.Frontend.CodePreparedInside
variable {G : HF.Formula 1} {θ : Fin 4 → Fin n}

def region (G : HF.Formula 1) : HF.Formula 0 := ex (andF Line.closedF G)

def ready (G : HF.Formula 1) (U : Fin n) :=
  andF (rename (fun _ => U) Line.closedF) (rename (fun _ => U) G)

theorem readyMap (f : Fin n → Fin m) :
    rename f (ready G U) = ready G (f U) := by
  rw [ready,Line.rename_and,Line.rename_comp,Line.rename_comp]
  rfl

theorem readySize (sm : depth G ≤ 2^245) (U : Fin n) : depth (ready G U) ≤ 2^245+1000 := by
  have c : depth Line.closedF ≤ 900 := by decide +kernel
  rw [ready,depth_and,depth_rename,depth_rename]
  omega

theorem readyPrice (sm : depth G ≤ 2^245) (U : Fin n) : price (ready G U) ≤ K := by
  have h := readySize sm U
  unfold price K
  omega

theorem openRegion :
    Order.closed n (region G) = ex (ready G 0) := by
  rw [Order.closed,region,Line.rename_ex,Line.rename_and,ready]
  have e : (Fin.cases 0 (Fin.succ ∘ (Fin.elim0 : Fin 0 → Fin n))) =
      (fun _ : Fin 1 => (0 : Fin (n+1))) := funext (Fin.cases rfl fun i => i.elim0)
  rw [e]

theorem packageRoom (sm : depth G ≤ 2^245) :
    price (telescope 4 3 (tables G))+64 ≤ K := by
  have a := Prepared.tablesSize sm
  rw [price,telescopeDepth]
  unfold K
  omega

private def fill (θ : Fin 4 → Fin n) (U D T : Fin n) : Fin 7 → Fin n :=
  Fin.cases U (Fin.cases D (Fin.cases T θ))

theorem assemble (sm : depth G ≤ 2^245) (θ : Fin 4 → Fin n)
    (ok : Pf Γ (ready G U) 0)
    (terms : Pf Γ (rename (two U T) Line.termsF) 0)
    (header : Pf Γ (rename (three U D (θ 0)) Line.headerF) 24)
    (diagram : Pf Γ (rename (three U D T) Line.diagramF) 24) :
    Pf Γ (rename θ (telescope 4 3 (tables G))) 156 := by
  let φ := fill θ U D T
  have c := ok.left (readyPrice sm U)
  have b := ok.right (readyPrice sm U)
  have kept : Pf Γ (rename φ records) 96 := by
    have q : depth (rename φ records) ≤ 2^245 :=
      (depth_rename ..).le.trans (Prepared.recordsSize.trans (by decide))
    suffices Fits Γ (rename φ records) 96 from this q
    simp only [records,Line.rename_and,Line.rename_comp,SetArithmetic.two_map,
      SetArithmetic.three_map]
    exact (done header).and ((done terms).and ((done diagram).and (done c)))
  have filled : Pf Γ (rename φ (tables G)) 120 := by
    have a := Prepared.tablesSize sm
    have room : price (rename φ (tables G)) ≤ K := by
      rw [price,depth_rename]; unfold K; omega
    rw [tables,Line.rename_and,Line.rename_comp] at room ⊢
    exact kept.andI b room
  have h := closeBlock (r:=4) (m:=3) (u:=tables G) (f:=φ) filled
    ((Nat.le_add_right _ 64).trans (packageRoom sm))
  have e : φ ∘ shiftSlots 4 3 = θ := by
    funext t
    rfl
  rw [e] at h
  exact h

end Q5Bounds.Frontend.SetProof.Prepared.Construct
end
