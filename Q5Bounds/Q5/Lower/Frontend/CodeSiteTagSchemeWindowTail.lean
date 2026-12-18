import Q5Bounds.Q5.Lower.Frontend.CodeSiteTagSchemeWindow
import Q5Bounds.Q5.Lower.Frontend.CodeSiteTagUnwrap

/-! # Agreement beyond the unobserved schema slots -/
noncomputable section
namespace Q5Bounds.Frontend.SetProof.Prepared.Tag.Scheme
open Q5Bounds.Q5.Lower
open LaverWA0 VonNeumannArithmetic
open CodeInduction Row Row.Rejection
open GraphKit (depth depth_and depth_ex depth_rename)
open Strong (Pf K fit pad carry get extra ap)
open SetArithmetic (rename)
open Row.MP (sat satMap satDepth)
open Source.Forcing.Arithmetic.Test (pairF numeralF tagged)
open Source.Forcing.Decoder (four four_map)
open MP.Witness.Reach (Base)
open Probe.Logic.Special.Alignment (bound boundMap boundSize same sameMap sameSize
  payload payloadMap payloadSize tagSmall index indexMap indexSize Address)
open private Line.rename_and Line.rename_ex Line.rename_number Line.rename_pair
  Line.rename_num Line.rename_comp from Q5Bounds.Q5.Lower.Frontend.CodeLineTheory
variable {n m d e : Nat} {Γ : List (HF.Formula n)} {Δ : List (HF.Formula m)}
    {f : Fin n → Fin m} {P Q : HF.Formula n}
    {U D T s t i j h x y a b z r w p q u v l M : Fin n} {k form : Bool}

open Probe.Logic.Special.Alignment (extendBound shiftSame)
open Unary.Alignment (Push readAgree withTagZero takeBoth)
open HistoryAgreement.Graph (Ground)
open DecoderArithmetic.Commutative (pred decompose casesF)
open Search.Reflection.Operation.Forward.Joint (adjoinF)
variable {s' t' c L R : Fin n}

open Probe.Logic.Special.Alignment (sameIntro zeroBound)
open Unary.Alignment (equalAt)
open Propositional (law)
variable {X : Fin n}
variable {G : HF.Formula 1} {Λ : List (HF.Formula 0)} {S : Fin 6 → Fin n}

private theorem identical (A : Supplied Γ G S Λ) (lX : Pf Γ (.mem X (S 2)) 0)
    (na : Pf Γ (number a) 0) (ta : Pf Γ (tagged 0 a i) 0) :
    Pf Γ (same (S 4) X X a a) (2^231+12) := by
  refine sameIntro (d:=2^231) ?_
  intro m Δ g e u v left right
  let B := A.map e
  exact Term.variableUnique B.basis B.ground (pad B.terms (by decide))
    (pad (carry e lX) (by decide)) (pad (MP.numMap e na) (by decide))
    (MP.Tag.mapTag e ta) (by decide) left right

private theorem popAt (A : Supplied Γ G S Λ) (paid : adjoinF ∈ Λ)
    (lX : Pf Γ (.mem X (S 2)) 0) (lt : Pf Γ (.mem t (S 2)) 0)
    (stack : Pf Γ (ordered h X t) 0)
    (ni : Pf Γ (number i) 0) (step : Pf Γ (successor i j) 0)
    (ta : Pf Γ (tagged 0 a i) 0) (tb : Pf Γ (tagged 0 b j) 0) :
    Pf Γ (equalAt (S 4) t X b a) (2^232) :=
  readAgree A.basis A.ground (pad A.terms (by decide)) (pad lt (by decide)) (pad lX (by decide))
    (by decide) tb ta (Unary.Lookup.boundTail A.basis A.ground (pad stack (by decide))
      (A.laws _ paid) ni step tb ta)

/-- An extra slot on the right moves every old stack index up by one. -/
theorem collectTail (A : Supplied Γ G S Λ) (paid : adjoinF ∈ Λ)
    (lX : Pf Γ (.mem X (S 2)) 0) (lt : Pf Γ (.mem t (S 2)) 0)
    (rt : Pf Γ (ordered b X t) 0) (i : Fin n) :
    Pf Γ (far true (S 4) X t i) (2^232+62) := by
  refine farIntro (d:=2^232+48) ?_
  intro m Δ f e x y nx _ sh
  refine pairIntro (d:=2^232+32) ?_
  intro o Θ g k a c na _ ta tc
  let j := Force.comp e k
  have stack := carry j rt
  rw [Order.renameOrdered] at stack
  have left := identical (A.map j) (carry j lX) na ta
  have right := popAt (A.map j) paid (carry j lX) (carry j lt) stack
    (MP.numMap k nx) (j:=g y) (carry k sh) ta tc
  have drop : Term.SameLookup Θ (g (f X)) (g (f X)) a a := by
    intro n' Ξ u ie m
    exact (GuardRewrite.Bi.refl _).pad (by decide)
  let R := A.map j
  have live := pad (carry j lX) (by decide : 0 ≤ 8192)
  exact shiftSame left (readAgree R.basis R.ground (pad R.terms (by decide)) live live
    (by decide) ta ta drop) right

private theorem twoPops (A : Supplied Γ G S Λ) (paid : adjoinF ∈ Λ)
    (lX : Pf Γ (.mem X (S 2)) 0) (lu : Pf Γ (.mem s (S 2)) 0)
    (lv : Pf Γ (.mem t (S 2)) 0)
    (ls : Pf Γ (ordered x X s) 0) (rt : Pf Γ (ordered b X t) 0)
    (nw : Pf Γ (number w) 0) (wi : Pf Γ (successor w i) 0)
    (wj : Pf Γ (successor w j) 0) :
    Pf Γ (pairOf (S 4) s t i j) (2^232+10048) := by
  refine withTagZero (P:=pairOf (S 4) s t i j) (d:=2^232+48) A.basis
    (pad nw (by decide)) ((pairOfSize ..).trans (by decide)) ?_
  intro m Δ f e a na ta
  rw [pairOfMap]
  refine pairIntro (d:=2^232+32) ?_
  intro o Θ g k c d _ _ tc td
  let l := Force.comp e k
  have L := carry l ls
  have R := carry l rt
  rw [Order.renameOrdered] at L R
  have root := MP.Tag.mapTag k ta
  have base := identical (A.map l) (carry l lX) (MP.numMap k na) root
  have left := popAt (A.map l) paid (carry l lX) (carry l lu) L (MP.numMap l nw)
    (j:=g (f i)) (carry l wi) root tc
  have right := popAt (A.map l) paid (carry l lX) (carry l lv) R (MP.numMap l nw)
    (j:=g (f j)) (carry l wj) root td
  exact shiftSame base left right

/-- Two possibly different heads on the same tail agree beyond the head. -/
theorem separateTail (A : Supplied Γ G S Λ) (paid : adjoinF ∈ Λ)
    (lX : Pf Γ (.mem X (S 2)) 0) (lu : Pf Γ (.mem s (S 2)) 0)
    (lv : Pf Γ (.mem t (S 2)) 0)
    (ls : Pf Γ (ordered x X s) 0) (rt : Pf Γ (ordered b X t) 0)
    (ni : Pf Γ (number i) 0) (ij : Pf Γ (successor i j) 0) :
    Pf Γ (far false (S 4) s t j) (2^233) := by
  refine pad (farIntro (d:=2^232+11072+2^222) ?_) (by decide)
  intro m Δ f e a c na out sh
  refine farPred (A.basis.map e) (MP.numMap e ni) (w:=f j) (carry e ij)
    na out ((pairOfSize ..).trans (by decide)) ?_
  intro Θ k nw step _
  rw [pairOfMap]
  let H := successor (0 : Fin (m+1)) c.succ
  let l := Force.comp e (Force.comp k (Force.addContext Θ H))
  have L := carry l ls
  have R := carry l rt
  rw [Order.renameOrdered] at L R
  have eq : Pf Θ (.eq a.succ c.succ) 0 := carry k sh
  have both := twoPops (A.map l) paid (carry l lX) (carry l lu) (carry l lv) L R
    (extra H nw) (extra H step) (j:=c.succ) (get List.mem_cons_self)
  exact both.inlineProof (otherStep ((A.basis.map e).map k) eq step)

end Q5Bounds.Frontend.SetProof.Prepared.Tag.Scheme
end
