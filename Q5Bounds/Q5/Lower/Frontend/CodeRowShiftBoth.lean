import Q5Bounds.Q5.Lower.Frontend.CodeRowShiftReverse
import Q5Bounds.Q5.Lower.Frontend.CodeRowUnaryScan

/-! # Simultaneous forward and reverse transfer on a given pair of stacks -/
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

def pairedTerms (head : Bool) (U T D N z a b : Fin n) :=
  andF (matching head false U T D N z a b) (reverseMatch head U T D N z a b)

theorem pairedTermsMap (f : Fin n → Fin m) :
    rename f (pairedTerms head U T D N z a b) =
      pairedTerms head (f U) (f T) (f D) (f N) (f z) (f a) (f b) := by
  rw [pairedTerms,Line.rename_and,matchingMap,reverseMatchMap]
  rfl

theorem pairedTermsSize (head : Bool) (U T D N z a b : Fin n) :
    depth (pairedTerms head U T D N z a b) ≤ 201 := by
  cases head
  · exact scannedBothSize false U T D N z b a
  exact scannedBothSize true U T D N z a b

theorem pairedUse (h : Pf Γ (pairedTerms head U T D N z a b) d)
    (u : Pf Γ (matchingAt head U T N z s t) 0) :
    Pf Γ (equalAt T s t a b) (d+34) ∧ Pf Γ (equalAt T t s b a) (d+34) := by
  have k := fit ((pairedTermsSize head U T D N z a b).trans (by decide))
  refine ⟨pad (matchingUse (h.left k) u) (by omega),?_⟩
  have v := h.right k
  unfold reverseMatch at v
  refine pad (rowUse (e:=0) (s:=t) (t:=s) v ((matchingSize ..).trans (by decide)) ?_) (by omega)
  rw [matchingAtMap]
  exact u

private theorem reverseIntro (body : ∀ {m} {Δ : List (HF.Formula m)} {f : Fin n → Fin m},
    Force.extend f Γ Δ → ∀ s t,
    Pf Δ (matchingAt head (f U) (f T) (f N) (f z) s t) 0 →
    Pf Δ (equalAt (f T) t s (f b) (f a)) d) :
    Pf Γ (reverseMatch head U T D N z a b) (d+10) := by
  let R := matchingAt head U.succ.succ T.succ.succ N.succ.succ z.succ.succ 0 1
  let H := Γ.map (rename Fin.succ)
  have i : Force.extend Fin.succ Γ H := fun _ h => List.mem_map_of_mem h
  have j := Force.comp i (Strong.bind H R)
  have p := body j 0 1 (get List.mem_cons_self)
  have q := p.impI.allI.allI
  apply q.enlarge _ le_rfl
  have h := matchingSize head U.succ.succ T.succ.succ N.succ.succ z.succ.succ 0 1
  simp only [Strong.K,price,max_le_iff,depth,R,Function.comp_apply,equalSize]
  omega

theorem pairedIntro (body : ∀ {m} {Δ : List (HF.Formula m)} {f : Fin n → Fin m},
    Force.extend f Γ Δ → ∀ s t,
    Pf Δ (matchingAt head (f U) (f T) (f N) (f z) s t) 0 →
    Pf Δ (equalAt (f T) s t (f a) (f b)) d ∧ Pf Δ (equalAt (f T) t s (f b) (f a)) d) :
    Pf Γ (pairedTerms head U T D N z a b) (d+34) := by
  have h : Pf Γ (matching head false U T D N z a b) (d+10) :=
    matchingIntro (fun e s t u => (body e s t u).1)
  exact pad (h.andI (reverseIntro (fun e s t u => (body e s t u).2))
    (fit ((pairedTermsSize ..).trans (by decide)))) (by omega)

theorem pairedVariables (A : Base Γ) (G : Ground Γ U)
    (paid : Order.closed n Rejection.Term.law ∈ Γ)
    (terms : Pf Γ (rename (two U T) Line.termsF) 8192)
    (na : Pf Γ (number a) 512) (nb : Pf Γ (number b) 512)
    (tb : Pf Γ (tagged k b v) 0) (hk : k ≤ 1)
    (fwd : Pf Γ (matching head false U T D N z a b) d) :
    Pf Γ (pairedTerms head U T D N z a b) (max d (2^232)+700) := by
  refine pad (pairedIntro (d:=max d (2^232)+650) ?_) (by omega)
  intro m Δ f e s t c
  obtain ⟨l,r,_⟩ := matchingParts c
  have h := carry e terms
  rw [Line.rename_comp,SetArithmetic.two_map] at h
  have p := carry e fwd
  rw [matchingMap] at p
  have q : Pf Δ (equalAt (f T) s t (f a) (f b)) (max d 0+10) := matchingUse p c
  have bck := reverseVariable (A.map e) (G.map e) (DecoderArithmetic.Values.closedMap e paid) h
    (pad l (by decide)) (pad r (by decide)) (MP.numMap e na) (MP.numMap e nb)
    (MP.Tag.mapTag e tb) hk q
  exact ⟨pad q (by omega),pad bck (by omega)⟩

theorem scannedVariables (A : Base Γ) (G : Ground Γ U)
    (paid : Order.closed n Rejection.Term.law ∈ Γ)
    (terms : Pf Γ (rename (two U T) Line.termsF) 8192)
    (na : Pf Γ (number a) 512) (nb : Pf Γ (number b) 512)
    (ta : Pf Γ (tagged j a u) 0) (tb : Pf Γ (tagged k b v) 0) (hj : j ≤ 1) (hk : k ≤ 1)
    (fwd : Pf Γ (scanned head false U T D N z a b) d) :
    Pf Γ (scannedBoth head U T D N z a b) (max d (2^232)+700) := by
  cases head
  · exact pairedVariables (head:=false) A G paid terms nb na ta hj fwd
  exact pairedVariables (head:=true) A G paid terms na nb tb hk fwd

end Q5Bounds.Frontend.SetProof.Row.Unary.Alignment
end
