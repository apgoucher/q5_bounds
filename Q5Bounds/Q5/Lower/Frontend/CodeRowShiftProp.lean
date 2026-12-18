import Q5Bounds.Q5.Lower.Frontend.CodeRowShiftRead
import Q5Bounds.Q5.Lower.Frontend.CodeRowLogicReflProp

/-! # Lifting propositional agreement through the unary comparison rows -/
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

open HistoryAgreement.Graph (Ground)
open MP.Witness.Reach (Base)
open MP (sat satDepth)
open MP.Tag (mapLit mapPair)
open Source.Forcing.Arithmetic.Test (numeralF pairF)
open Propositional (law)
open Strong (carry)
open GuardRewrite (Bi)
open Row.Rejection
open Rejection.Probe.Logic.Special.Alignment (linkage paired)
open private Row.Rejection.Probe.Logic.Special.Alignment.constantTo
  from Q5Bounds.Q5.Lower.Frontend.CodeRowLogicReflProp
variable {Δ : List (HF.Formula m)} {g : Fin n → Fin m}
    {h w j i' j' r τ : Fin n}

theorem belowMatching {s t : Fin m} (g₁ : Force.extend g Γ Δ) (w : Pf Δ (matchingAt head (g U) (g T) (g N) (g z) s t) 0)
    (child : Pf Γ (matching head true U T D N z a b) d) :
    Bi Δ (sat (g U) (g D) (g a) s) (sat (g U) (g D) (g b) t) Strong.K (d+34) := by
  have c := carry g₁ child
  rw [matchingMap] at c
  have u : Pf Δ (law (sat (g U) (g D) (g a) s) (sat (g U) (g D) (g b) t)) (d+10) :=
    pad (matchingUse c w) (by omega)
  have h := fit (p:=law (sat (g U) (g D) (g a) s) (sat (g U) (g D) (g b) t))
    (by simp only [law,depth_and,depth,satDepth];decide)
  exact Bi.ofProofs (u.left h) (u.right h)

theorem matchingBinary {op : Nat} (hop : op ∈ [5,6,7,8]) (A : Base Γ) (G : Ground Γ U)
    (na : Pf Γ (number a) 512) (ni : Pf Γ (number i) 512) (nj : Pf Γ (number j) 512)
    (label : Pf Γ (numeralF h op) 0) (outer : Pf Γ (pairF h r a) 0) (inner : Pf Γ (pairF i j r) 0)
    (nb : Pf Γ (number b) 512) (ni' : Pf Γ (number i') 512) (nj' : Pf Γ (number j') 512)
    (label' : Pf Γ (numeralF w op) 0) (outer' : Pf Γ (pairF w τ b) 0) (inner' : Pf Γ (pairF i' j' τ) 0)
    (child₁ : Pf Γ (matching head true U T D N z i i') d)
    (child₂ : Pf Γ (matching head true U T D N z j j') d) :
    Pf Γ (matching head true U T D N z a b) (max d (2^232)+2400) := by
  refine matchingIntro (d:=max d (2^232)+2390) ?_
  intro m Δ g e s t u
  obtain ⟨l,r,_⟩ := matchingParts u
  have p := Gate.binaryShort (D:=g D) op hop (A.map e) (G.map e) (pad l (by decide))
    (MP.numMap e na) (MP.numMap e ni) (MP.numMap e nj)
    (mapLit e label) (mapPair e outer) (mapPair e inner)
  have q := Gate.binaryShort (D:=g D) op hop (A.map e) (G.map e) (pad r (by decide))
    (MP.numMap e nb) (MP.numMap e ni') (MP.numMap e nj')
    (mapLit e label') (mapPair e outer') (mapPair e inner')
  have k := paired hop (belowMatching e u child₁) (belowMatching e u child₂)
  exact pad (linkage ((Gate.satCombineSize ..).trans (by decide))
    ((Gate.satCombineSize ..).trans (by decide)) p q k) (by omega)

theorem matchingNeg (A : Base Γ) (G : Ground Γ U)
    (na : Pf Γ (number a) 512) (nh : Pf Γ (number h) 512) (ni : Pf Γ (number i) 512)
    (label : Pf Γ (numeralF h 4) 0) (outer : Pf Γ (pairF h i a) 0)
    (nb : Pf Γ (number b) 512) (nw : Pf Γ (number w) 512) (nj : Pf Γ (number j) 512)
    (label' : Pf Γ (numeralF w 4) 0) (outer' : Pf Γ (pairF w j b) 0)
    (child : Pf Γ (matching head true U T D N z i j) d) :
    Pf Γ (matching head true U T D N z a b) (max d (2^232)+2400) := by
  refine matchingIntro (d:=max d (2^232)+2390) ?_
  intro m Δ g e s t u
  obtain ⟨l,r,_⟩ := matchingParts u
  have p := Gate.negShort (D:=g D) (A.map e) (G.map e) (pad l (by decide))
    (MP.numMap e na) (MP.numMap e nh) (MP.numMap e ni) (mapLit e label) (mapPair e outer)
  have q := Gate.negShort (D:=g D) (A.map e) (G.map e) (pad r (by decide))
    (MP.numMap e nb) (MP.numMap e nw) (MP.numMap e nj) (mapLit e label') (mapPair e outer')
  exact pad (linkage (by rw [depth,satDepth,depth];decide)
    (by rw [depth,satDepth,depth];decide) p q (belowMatching e u child).not) (by omega)

theorem matchingConstant (v : Bool) (A : Base Γ) (G : Ground Γ U)
    (na : Pf Γ (number a) 512) (nh : Pf Γ (number h) 512) (ni : Pf Γ (number i) 512)
    (label : Pf Γ (numeralF h (if v then 1 else 0)) 0) (outer : Pf Γ (pairF h i a) 0)
    (zero : Pf Γ (numeralF i 0) 0) :
    Pf Γ (matching head true U T D N z a a) (2^232+2400) := by
  refine matchingIntro (d:=2^232+2390) ?_
  intro m Δ g e s t u
  obtain ⟨l,r,_⟩ := matchingParts u
  have p := Gate.constantShort (D:=g D) v (A.map e) (G.map e) (pad l (by decide))
    (MP.numMap e na) (MP.numMap e nh) (MP.numMap e ni) (mapLit e label) (mapPair e outer)
    (mapLit e zero)
  have q := Gate.constantShort (D:=g D) v (A.map e) (G.map e) (pad r (by decide))
    (MP.numMap e na) (MP.numMap e nh) (MP.numMap e ni) (mapLit e label) (mapPair e outer)
    (mapLit e zero)
  exact pad ((Row.Rejection.Probe.Logic.Special.Alignment.constantTo p q).andI (Row.Rejection.Probe.Logic.Special.Alignment.constantTo q p)
    (fit (by simp only [depth_and,depth,satDepth];decide))) (by decide)

theorem scannedBinary {op : Nat} (hop : op ∈ [5,6,7,8]) (A : Base Γ) (G : Ground Γ U)
    (na : Pf Γ (number a) 512) (ni : Pf Γ (number i) 512) (nj : Pf Γ (number j) 512)
    (label : Pf Γ (numeralF h op) 0) (outer : Pf Γ (pairF h r a) 0) (inner : Pf Γ (pairF i j r) 0)
    (nb : Pf Γ (number b) 512) (ni' : Pf Γ (number i') 512) (nj' : Pf Γ (number j') 512)
    (label' : Pf Γ (numeralF w op) 0) (outer' : Pf Γ (pairF w τ b) 0) (inner' : Pf Γ (pairF i' j' τ) 0)
    (child₁ : Pf Γ (scanned head true U T D N z i i') d)
    (child₂ : Pf Γ (scanned head true U T D N z j j') d) :
    Pf Γ (scanned head true U T D N z a b) (max d (2^232)+2400) := by
  cases head
  · exact matchingBinary (head:=false) hop A G nb ni' nj' label' outer' inner'
      na ni nj label outer inner child₁ child₂
  exact matchingBinary (head:=true) hop A G na ni nj label outer inner
    nb ni' nj' label' outer' inner' child₁ child₂

theorem scannedNeg (A : Base Γ) (G : Ground Γ U)
    (na : Pf Γ (number a) 512) (nh : Pf Γ (number h) 512) (ni : Pf Γ (number i) 512)
    (label : Pf Γ (numeralF h 4) 0) (outer : Pf Γ (pairF h i a) 0)
    (nb : Pf Γ (number b) 512) (nw : Pf Γ (number w) 512) (nj : Pf Γ (number j) 512)
    (label' : Pf Γ (numeralF w 4) 0) (outer' : Pf Γ (pairF w j b) 0)
    (child : Pf Γ (scanned head true U T D N z i j) d) :
    Pf Γ (scanned head true U T D N z a b) (max d (2^232)+2400) := by
  cases head
  · exact matchingNeg (head:=false) A G nb nw nj label' outer'
      na nh ni label outer child
  exact matchingNeg (head:=true) A G na nh ni label outer nb nw nj label' outer' child

theorem scannedConstant (v : Bool) (A : Base Γ) (G : Ground Γ U)
    (na : Pf Γ (number a) 512) (nh : Pf Γ (number h) 512) (ni : Pf Γ (number i) 512)
    (label : Pf Γ (numeralF h (if v then 1 else 0)) 0) (outer : Pf Γ (pairF h i a) 0)
    (zero : Pf Γ (numeralF i 0) 0) :
    Pf Γ (scanned head true U T D N z a a) (2^232+2400) := by
  cases head
  · exact matchingConstant (head:=false) v A G na nh ni label outer zero
  exact matchingConstant (head:=true) v A G na nh ni label outer zero

end Q5Bounds.Frontend.SetProof.Row.Unary.Alignment
end
