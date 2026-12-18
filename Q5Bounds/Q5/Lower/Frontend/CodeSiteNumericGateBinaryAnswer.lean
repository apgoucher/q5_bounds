import Q5Bounds.Q5.Lower.Frontend.CodeSiteNumericGateArrow
import Q5Bounds.Q5.Lower.Frontend.CodeSiteNumericGateNegation
import Q5Bounds.Q5.Lower.Frontend.CodeSiteNumericBinary
import Q5Bounds.Q5.Lower.Frontend.CodeSiteNumericBinaryBit

/-! # Choosing both child bits and certifying a binary answer -/
noncomputable section
namespace Q5Bounds.Frontend.SetProof.Prepared.Comparison.Root.Proof.Scan.Truth
open Q5Bounds.Q5.Lower
open LaverWA0 VonNeumannArithmetic CodeInduction
open SetArithmetic (rename three)
open Strong (Pf K pad carry ap get extra fit room)
open Source.Forcing.Arithmetic.Test (pairF numeralF)
open GraphKit (depth depth_rename depth_and depth_ex)
open Search.Reflection.Operation.Forward.Joint (adjoinF)
open Row.MP.Witness.Reach (Base)
open Row.MP (sat satDepth satMap)
open Row.Rejection.Trail (Fits done)
open HistoryAgreement.Graph (Ground)
open private Line.rename_number Line.rename_num Line.rename_pair
  from Q5Bounds.Q5.Lower.Frontend.CodeLineTheory
variable {n m d k : Nat} {Γ : List (HF.Formula n)} {Δ : List (HF.Formula m)}
  {g : Fin n → Fin m} {N H U D a b u v w t i j x y z o p q σ : Fin n}
  {G : HF.Formula 1} {s : Fin 6 → Fin n} {Λ : List (HF.Formula 0)}
attribute [local irreducible] combined Rest.rest

open Row.Propositional (law)
open GuardRewrite (Bi)
open Source.Forcing.Decoder (four four_map)
variable {c W S A T : Fin n} {R : HF.Formula 5} {e : Nat}

variable {r : Fin n} {P Q : HF.Formula n}
local notation "sg" => Row.Propositional.signed

private theorem selectSign (sp : depth P ≤ 1000) (sq : depth Q ≤ 4000)
    (step : ∀ (v : Bool) {Δ : List (HF.Formula n)}, Force.extend id Γ Δ →
      Pf Δ (sg v P) 0 → Pf Δ Q d) :
    Pf Γ Q (d+24) := by
  have forward : Pf Γ (P.imp Q) (d+2) :=
    (done (step true (Force.addContext Γ P) (get List.mem_cons_self))).imp
      (by rw [depth];omega)
  have backward : Pf Γ ((P.imp .bot).imp Q) (d+2) :=
    (done (step false (Force.addContext Γ (P.imp .bot)) (get List.mem_cons_self))).imp
      (by rw [depth,depth,depth];omega)
  let L := Q.imp .bot
  have t := ap (get (Γ:=P::L::Γ) (p:=L) (d:=0) (.tail _ List.mem_cons_self))
    (ap (extra P (extra L forward)) (get (d:=0) List.mem_cons_self))
  have u : Pf (L::Γ) (P.imp .bot) (d+6) :=
    t.impI.enlarge (by simp only [price,depth,K];omega) (by omega)
  have f := ap (get (Γ:=L::Γ) (p:=L) (d:=0) List.mem_cons_self)
    (ap (extra L backward) u)
  exact f.impI.classical.enlarge (by simp only [price,K,L,depth];omega) (by omega)

private def choice (v : Bool) (i z : Fin n) : Fin n := if v then i else z

private theorem chooseChild (one : Pf Γ (numeralF i 1) 0) (zero : Pf Γ (numeralF z 0) 0)
    (yes : Pf Γ (signed (combined Rest.rest) U D x p σ w i) 8200)
    (no : Pf Γ (signed (combined Rest.rest) U D x p σ w z) 8200)
    (v : Bool) (sign : Pf Γ (sg v (sat U D p σ)) 0) :
    Pf Γ (numeralF (choice v i z) (truthTag v)) 0 ∧
    Pf Γ (CanHit (combined Rest.rest) 1 x w (choice v i z)) 8226 := by
  have sm (b : Fin n) := fit ((signedSize
    (Prefix.sizeGood.trans (by decide)) U D x p σ w b).trans (by decide))
  cases v with
  | true => exact ⟨one,pad (ap (ap (yes.left (sm i)) sign) one) (by decide)⟩
  | false => exact ⟨zero,pad (ap (ap (no.right (sm z)) sign) zero) (by decide)⟩

private theorem follow (gate : GateKind) (v : Bool)
    (branch : Bi Γ (sat U D b σ) (gate.rel (sat U D p σ) (sat U D q σ)) K (2^234))
    (sign : Pf Γ (sg v (sat U D b σ)) 0) :
    Pf Γ (sg v (gate.rel (sat U D p σ) (sat U D q σ))) (2^234+8) := by
  have h := gateSize gate U D p q σ
  cases v with
  | true => exact pad (branch.use sign (by simp only [price,K,depth,satDepth];omega)) (by decide)
  | false => exact pad (branch.not.use sign
      (by simp only [GuardRewrite.neg,price,K,depth,satDepth];omega)) (by decide)

open private renameId from Q5Bounds.Q5.Lower.Frontend.CodeSetBlock

private theorem weakening {Δ : List (HF.Formula n)} (e : Force.extend id Γ Δ) : ∀ T ∈ Γ, T ∈ Δ := by
  intro T h
  have q := e T h
  rw [renameId] at q
  exact q

theorem binaryAnswered (book : Tag.Supplied Γ G s Λ) (reg : Registered Λ)
    (add : adjoinF ∈ Λ) (gate : GateKind)
    (tag : Pf Γ (numeralF t gate.tag) 0) (link : Pf Γ (pairF x y r) 0)
    (pr : Pf Γ (pairF t r a) 0)
    (na : Pf Γ (number a) 0) (nw : Pf Γ (number w) 0) (no : Pf Γ (number o) 0)
    (zero : Pf Γ (numeralF z 0) 0) (one : Pf Γ (numeralF i 1) 0)
    (branch : Bi Γ (sat (s 2) (s 3) b σ)
      (gate.rel (sat (s 2) (s 3) p σ) (sat (s 2) (s 3) q σ)) K (2^234))
    (leftOne : Pf Γ (signed (combined Rest.rest) (s 2) (s 3) x p σ w i) 8200)
    (leftZero : Pf Γ (signed (combined Rest.rest) (s 2) (s 3) x p σ w z) 8200)
    (rightOne : Pf Γ (signed (combined Rest.rest) (s 2) (s 3) y q σ w i) 8200)
    (rightZero : Pf Γ (signed (combined Rest.rest) (s 2) (s 3) y q σ w z) 8200) :
    Pf Γ (signed (combined Rest.rest) (s 2) (s 3) a b σ w o)
      (2^237+2^235+2^234+50076) := by
  let d := 2^237+2^235+2^234+50000
  have sm := (signedSize (Prefix.sizeGood.trans (by decide)) (s 2) (s 3) a b σ w o).trans
    (show 1140 ≤ 4000 by decide)
  refine selectSign (P:=sat (s 2) (s 3) p σ) (d:=d+52) (by rw [satDepth];decide) sm ?_
  intro l Δ el left
  refine selectSign (P:=sat (s 2) (s 3) q σ) (d:=d+28) (by rw [satDepth];decide) sm ?_
  intro j Θ er right
  refine bySign (d:=d) ?_
  intro v Ξ h sign bit
  have hi := Force.comp er h
  have e := Force.comp el hi
  have f := weakening e
  have B := book.map e
  have y₁ := chooseChild (one.weaken f) (zero.weaken f)
    (leftOne.weaken f) (leftZero.weaken f) l (left.weaken (weakening hi))
  have y₂ := chooseChild (one.weaken f) (zero.weaken f)
    (rightOne.weaken f) (rightZero.weaken f) j (right.weaken (weakening h))
  have ok := follow gate v (branch.weaken f) sign
  have ans := binaryBit B.basis B.ground gate v l j ok
    (left.weaken (weakening hi)) (right.weaken (weakening h)) (one.weaken f) bit y₁.1 y₂.1
  exact pad (binaryHit B reg add gate (tag.weaken f) (link.weaken f) (pr.weaken f)
    (na.weaken f) (nw.weaken f) (no.weaken f) (one.weaken f) ans y₁.2 y₂.2)
    (by unfold d;decide)

end Q5Bounds.Frontend.SetProof.Prepared.Comparison.Root.Proof.Scan.Truth
end

