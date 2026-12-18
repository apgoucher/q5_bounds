import Q5Bounds.Q5.Lower.Frontend.CodeRowBinderAlignNext
import Q5Bounds.Q5.Lower.Frontend.CodeRowBinderAlignHead
import Q5Bounds.Q5.Lower.Frontend.CodeRowBinderAlignChecked

/-! # Reindexing a generalization at the actual supplied head -/
noncomputable section
namespace Q5Bounds.Frontend.SetProof.Row.Unary.Alignment
open Q5Bounds.Q5.Lower
open Q5Bounds.Choice.SetForcing.Certificate (tripleF)
open LaverWA0 VonNeumannArithmetic
open CodeInduction
open SetArithmetic (rename two three)
open GraphKit (depth depth_and depth_ex depth_rename)
open Strong (Pf K get pad extra carry fit room ap bind)
open HistoryAgreement.Graph (Ground)
open DecoderLookup (orderedDepth)
open private Line.rename_and Line.rename_ex Line.rename_comp
  from Q5Bounds.Q5.Lower.Frontend.CodeLineTheory
variable {n m d e : Nat} {Γ : List (HF.Formula n)}
    {f : Fin n → Fin m} {p q : HF.Formula n} {R : HF.Formula (n+2)} {formula : Bool}
    {U D a b c i j r s x y u v L T w z N t l h : Fin n}

open Propositional (law)
open MP (sat satMap satDepth)
open Rejection.Term (tripleMap)
open Source.Forcing.Arithmetic.Test (tagged numeralF pairF)
open MP.Witness.Reach (Base)
open DecoderLookup (entryDepth iffF iffDepth)
open Rejection.Trail (Fits done)
open private Line.rename_num Line.rename_pair Line.rename_number
  from Q5Bounds.Q5.Lower.Frontend.CodeLineTheory
variable {Δ : List (HF.Formula m)} {P : HF.Formula n}
open Search.Reflection.Operation.Forward.Joint (adjoinF)
open DecoderArithmetic.Values (closedMap)

theorem reindex (paid : Order.closed n Rejection.Term.law ∈ Γ)
    (sep : Order.closed n (RawSeparate.sepF assignTest) ∈ Γ)
    (add : Order.closed n adjoinF ∈ Γ) : Reindex Γ U T N x := by
  intro m Δ f j A G terms nN h t z head _ live stack ez
  let Q := assigns (f U) (f T) (f N) z t
  have a := closedMap j paid
  refine pad (withNextShift (P:=Q) (d:=2^238) A G a (closedMap j sep) (closedMap j add)
      terms live head nN ((assignsSize ..).trans (by decide)) ?_) (by decide)
  intro l Θ g k s L p F
  have b := closedMap k a
  have u := F.free b (carry k head) p
  have o := carry k stack
  rw [Order.renameOrdered] at o
  have w := F.head b (carry k head) p (MP.numMap k nN) o (carry k ez)
  unfold Q
  rw [assignsMap]
  refine pad (d:=max 0 (max (2^237+600032) (2^237+2^234+24)+24)+24+12) ?_ (by decide)
  apply Fits.some s _ ((assignsSize ..).trans (by decide))
  rw [Line.rename_and,rename,Line.rename_and,freeMap,headMap]
  exact (done F.assigned).and ((done u).and (done w))

end Q5Bounds.Frontend.SetProof.Row.Unary.Alignment
