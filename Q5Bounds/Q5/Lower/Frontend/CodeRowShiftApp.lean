import Q5Bounds.Q5.Lower.Frontend.CodeRowShiftBoth
import Q5Bounds.Q5.Lower.Frontend.CodeRowShiftApplication

/-! # Application preserves simultaneous forward and reverse transfer -/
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

variable {j k : Nat} {u v w y : Fin n}

open Rejection.Probe.Logic.Special.Alignment (Application)
variable {w' : Fin n}

theorem applicationMove (A : Base Γ) (G : Ground Γ U)
    (terms : Pf Γ (rename (two U T) Line.termsF) 8192)
    (l : Pf Γ (.mem s U) 8192) (r : Pf Γ (.mem t U) 8192)
    (left : Application Γ a i) (right : Application Γ b w)
    (eq : Pf Γ (equalAt T s t i w) d) :
    Pf Γ (equalAt T s t a b) (max d (2^232)+36) := by
  let P := tripleF T.succ a.succ s.succ 0
  have e := bind Γ P
  have h := carry e terms
  rw [Line.rename_comp,SetArithmetic.two_map] at h
  have k := carry e eq
  rw [equalMap] at k
  have y := (left.map e).out (u:=0) (A.map e) (G.map e) h (carry e l) (get List.mem_cons_self)
  have fwd := equalUse k y
  let Q := tripleF T.succ w.succ t.succ 0
  have u := Force.addContext (P :: Γ.map (rename Fin.succ)) Q
  have p := Rejection.Term.parentTriple (x:=0) ((A.map e).map u) ((G.map e).map u)
    (extra Q h) (extra Q (carry e r)) ((right.map e).map u) (get List.mem_cons_self)
  have z₀ := ap (p.impI.enlarge
    (max_le le_rfl (fit (by simp only [depth,Q,tripleDepth];decide))) le_rfl) fwd
  apply z₀.impI.allI.enlarge _ (by omega)
  simp only [Strong.K,price,depth,P,tripleDepth]
  decide

theorem pairedApplication (A : Base Γ) (G : Ground Γ U)
    (terms : Pf Γ (rename (two U T) Line.termsF) 8192)
    (left : Application Γ a i) (right : Application Γ b w)
    (child : Pf Γ (pairedTerms head U T D N z i w) d) :
    Pf Γ (pairedTerms head U T D N z a b) (max d (2^232)+128) := by
  refine pad (pairedIntro (d:=max d (2^232)+90) ?_) (by omega)
  intro m Δ g e s t c
  obtain ⟨l,r,_⟩ := matchingParts c
  have p := carry e child
  rw [pairedTermsMap] at p
  obtain ⟨fwd,bck⟩ := pairedUse p c
  have h := carry e terms
  rw [Line.rename_comp,SetArithmetic.two_map] at h
  exact ⟨pad (applicationMove (A.map e) (G.map e) h (pad l (by decide)) (pad r (by decide))
    (left.map e) (right.map e) fwd) (by omega),
    pad (applicationMove (A.map e) (G.map e) h (pad r (by decide)) (pad l (by decide))
      (right.map e) (left.map e) bck) (by omega)⟩

theorem scannedApplication (A : Base Γ) (G : Ground Γ U)
    (terms : Pf Γ (rename (two U T) Line.termsF) 8192)
    (left : Application Γ a i) (right : Application Γ b w)
    (child : Pf Γ (scannedBoth head U T D N z i w) d) :
    Pf Γ (scannedBoth head U T D N z a b) (max d (2^232)+128) := by
  cases head
  · exact pairedApplication (head:=false) A G terms right left child
  exact pairedApplication (head:=true) A G terms left right child

end Q5Bounds.Frontend.SetProof.Row.Unary.Alignment
end
