import Q5Bounds.Q5.Lower.Frontend.CodeSiteTagSchemeAtomLawRead
import Q5Bounds.Q5.Lower.Frontend.CodeSiteTagSchemeBody
import Q5Bounds.Q5.Lower.Frontend.CodeSiteTagAtomDiagram
import Q5Bounds.Q5.Lower.Frontend.CodeRowLogicReflAtom

/-! # Equality and membership under the two permitted changes of stack

The diagram reads the two atoms on their actual stacks. For each
argument, agreement of all observed results plus term totality gives
both directions of transport for that result.
-/
noncomputable section
namespace Q5Bounds.Frontend.SetProof.Prepared.Tag.Scheme
open Q5Bounds.Q5.Lower LaverWA0 VonNeumannArithmetic
open CodeInduction Row Row.Rejection
open Strong (Pf pad carry)
open Source.Forcing.Arithmetic.Test (tagged)
open Probe.Logic.Special.Alignment (Atomic convert transferMeaning linkage meaningSize same payload)
open GuardRewrite (Bi)
variable {n : Nat} {Γ : List (HF.Formula n)} {G : HF.Formula 1}
  {Λ : List (HF.Formula 0)} {S : Fin 6 → Fin n}
  {k : Bool} {op : Nat} {z d1 d2 d3 i i' j j' x y x' y' a b : Fin n}

private theorem equalOutputs {s t : Fin n} (u : Supplied Γ G S Λ) (paid : Term.law ∈ Λ)
    (ls : Pf Γ (.mem s (S 2)) 8192) (lt : Pf Γ (.mem t (S 2)) 8192)
    (hk : op = 2 ∨ op = 3) (left : Atomic Γ op a x y) (right : Atomic Γ op b x' y')
    (p : Pf Γ (same (S 4) s t x x') (512+502000))
    (q : Pf Γ (same (S 4) s t y y') (512+502000)) :
    Pf Γ (payload true (S 2) (S 4) (S 3) s t a b) (2^232+25000) := by
  have registered := u.laws _ paid
  have terms := pad u.terms (show 72 ≤ 8192 by decide)
  obtain ⟨l,l'⟩ := convert (T:=S 4) u.basis u.ground registered terms ls lt left.left right.left p
  obtain ⟨r,r'⟩ := convert (T:=S 4) u.basis u.ground registered terms ls lt left.right right.right q
  have both := Bi.ofProofs (transferMeaning op l r) (transferMeaning op l' r')
  have hl := atomicReading u.basis u.ground u ls hk left
  have hr := atomicReading u.basis u.ground u lt hk right
  have linked := linkage ((meaningSize ..).trans (by decide))
    ((meaningSize ..).trans (by decide)) hl hr both
  exact pad linked (by decide)

attribute [local irreducible] payload same body agrees halves window tagged

theorem stepAtom (u : Supplied Γ G S Λ) (paid : Term.law ∈ Λ)
    (z1 : Pf Γ (successor z d1) 0) (z2 : Pf Γ (successor d1 d2) 0)
    (z3 : Pf Γ (successor d2 d3) 0)
    (first : Slot Γ k d1 d2 d3 i i') (second : Slot Γ k d1 d2 d3 j j')
    (ni : Pf Γ (number i) 512) (nj : Pf Γ (number j) 512)
    (hk : op = 2 ∨ op = 3) (left : Atomic Γ op a x y) (right : Atomic Γ op b x' y')
    (tx : Pf Γ (tagged 0 x i) 36) (ty : Pf Γ (tagged 0 y j) 36)
    (tx' : Pf Γ (tagged 0 x' i') 36) (ty' : Pf Γ (tagged 0 y' j') 36) :
    Pf Γ (body k (S 2) (S 4) (S 3) z a b) (2^233) := by
  refine pad (bodyIntro (d:=2^232+25000) ?_) (by decide)
  intro m Δ f e s t h
  have data := u.map e
  obtain ⟨ls,lt,window⟩ := unpack h
  have ls' := pad ls (show 24 ≤ 8192 by decide)
  have lt' := pad lt (show 48 ≤ 8192 by decide)
  have halves := windowRead (i:=f d1) (j:=f d2) (h:=f d3) window (carry e z1) (carry e z2) (carry e z3)
  have L := left.map e
  have R := right.map e
  have p := (first.map e).read data.basis halves (MP.numMap e ni)
    L.left R.left (MP.Tag.mapTag e tx) (MP.Tag.mapTag e tx')
  have q := (second.map e).read data.basis halves (MP.numMap e nj)
    L.right R.right (MP.Tag.mapTag e ty) (MP.Tag.mapTag e ty')
  exact equalOutputs (S:=f ∘ S) data paid ls' lt' hk L R p q

end Q5Bounds.Frontend.SetProof.Prepared.Tag.Scheme
end
