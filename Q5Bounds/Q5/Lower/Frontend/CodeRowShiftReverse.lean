import Q5Bounds.Q5.Lower.Frontend.CodeRowBinderAlignUse
import Q5Bounds.Q5.Lower.Frontend.CodeRowBinderAlignHead
import Q5Bounds.Q5.Lower.Frontend.CodeRowTermInduct
import Q5Bounds.Q5.Lower.Frontend.CodeRowTermUnique

/-! # Reversing variable comparisons on two live stacks -/
noncomputable section
namespace Q5Bounds.Frontend.SetProof.Row.Unary.Alignment
open Q5Bounds.Q5.Lower
open Q5Bounds.Choice.SetForcing.Certificate (tripleF)
open LaverWA0 VonNeumannArithmetic
open CodeInduction
open SetArithmetic (rename two)
open GraphKit (depth depth_ex depth_and depth_rename)
open Strong (Pf pad ap fit room get)
open DecoderLookup (orderedDepth entryDepth iffF)
open Source.Forcing.Arithmetic.Test (tagged)
open Rejection.Term (tripleMap)
open private Line.rename_number Line.rename_and Line.rename_comp Line.rename_ex Line.rename_or
  Line.rename_pair Line.rename_num from Q5Bounds.Q5.Lower.Frontend.CodeLineTheory

variable {n m d e : Nat} {Γ : List (HF.Formula n)} {i T N a z x U D b s t : Fin n}
    {head formula : Bool}

open Strong (carry extra bind)
open HistoryAgreement.Graph (Ground)
open MP.Witness.Reach (Base)
open Rejection.Term (totality totalSize)
open GuardRewrite.Lookup (tripleDepth)
open private Shifted.valueMap from Q5Bounds.Q5.Lower.Frontend.CodeRowBinderAlignHead
variable {j k : Nat} {u v w y : Fin n}

private theorem reverseAtValue (A : Base Γ) (G : Ground Γ U)
    (terms : Pf Γ (rename (two U T) Line.termsF) 8192)
    (r : Pf Γ (.mem t U) 8192) (nb : Pf Γ (number b) 512)
    (tb : Pf Γ (tagged k b v) 0) (hk : k ≤ 1)
    (fwd : Pf Γ (equalAt T s t a b) d) (given : Pf Γ (tripleF T b t y) 0)
    (first : Pf Γ (tripleF T a s x) 0) : Pf Γ (tripleF T a s y) (max d (2^231)+512) := by
  let R := tripleF T b t x
  have e := Force.addContext Γ R
  have p := Rejection.Term.variableUnique (A.map e) (G.map e)
    (extra R terms) (extra R r) (extra R nb) (extra R tb) hk
    (extra R given) (x:=x) (get List.mem_cons_self)
  have q := pad (ap (p.impI.enlarge
    (max_le le_rfl (fit (by simp only [depth,R,tripleDepth];decide))) le_rfl)
      (equalUse fwd first)) (show _ ≤ max d (2^231)+8 by omega)
  have h := Shifted.valueMap (A.eq.push (.eq y x)) (T:=T) (b:=a) (t:=s)
    (y:=y) (h:=x) (extra _ first) (get List.mem_cons_self)
  exact pad (h.inlineProof q) (by omega)

private theorem reverseAt (A : Base Γ) (G : Ground Γ U)
    (paid : Order.closed n Rejection.Term.law ∈ Γ)
    (terms : Pf Γ (rename (two U T) Line.termsF) 8192)
    (l : Pf Γ (.mem s U) 8192) (r : Pf Γ (.mem t U) 8192)
    (na : Pf Γ (number a) 512) (nb : Pf Γ (number b) 512)
    (tb : Pf Γ (tagged k b v) 0) (hk : k ≤ 1)
    (fwd : Pf Γ (equalAt T s t a b) d) (given : Pf Γ (tripleF T b t y) 0) :
    Pf Γ (tripleF T a s y) (max d (2^232)+600) := by
  have q := totality A G paid terms l na
  let P := tripleF T.succ a.succ s.succ 0
  have e := bind Γ P
  have h := carry e terms
  rw [Line.rename_comp,SetArithmetic.two_map] at h
  have eq := carry e fwd
  rw [equalMap] at eq
  have b₀ := carry e given
  rw [tripleMap] at b₀
  have w := reverseAtValue (A.map e) (G.map e) h (carry e r) (MP.numMap e nb)
    (MP.Tag.mapTag e tb) hk eq b₀ (x:=0) (get List.mem_cons_self)
  refine pad (q.exE (e:=max d (2^231)+512) (p:=P) (q:=tripleF T a s y) ?_
    (room ((totalSize ..).le.trans (by decide))) (room ((tripleDepth ..).le.trans (by decide)))) (by omega)
  rw [tripleMap]
  exact w

/-- Source totality provides a value before target uniqueness identifies
that value with the actual output supplied by the reverse direction. -/
theorem reverseVariable (A : Base Γ) (G : Ground Γ U)
    (paid : Order.closed n Rejection.Term.law ∈ Γ)
    (terms : Pf Γ (rename (two U T) Line.termsF) 8192)
    (l : Pf Γ (.mem s U) 8192) (r : Pf Γ (.mem t U) 8192)
    (na : Pf Γ (number a) 512) (nb : Pf Γ (number b) 512)
    (tb : Pf Γ (tagged k b v) 0) (hk : k ≤ 1)
    (fwd : Pf Γ (equalAt T s t a b) d) :
    Pf Γ (equalAt T t s b a) (max d (2^232)+608) := by
  let P := tripleF T.succ b.succ t.succ 0
  have e := bind Γ P
  have h := carry e terms
  rw [Line.rename_comp,SetArithmetic.two_map] at h
  have eq := carry e fwd
  rw [equalMap] at eq
  have w := reverseAt (A.map e) (G.map e) (DecoderArithmetic.Values.closedMap e paid)
    h (carry e l) (carry e r) (MP.numMap e na) (MP.numMap e nb) (MP.Tag.mapTag e tb) hk
    eq (y:=0) (get List.mem_cons_self)
  apply w.impI.allI.enlarge _ (by omega)
  simp only [Strong.K,price,depth,P,tripleDepth]
  decide

end Q5Bounds.Frontend.SetProof.Row.Unary.Alignment
end
