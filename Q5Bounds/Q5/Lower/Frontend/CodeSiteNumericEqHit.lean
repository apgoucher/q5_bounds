import Q5Bounds.Q5.Lower.Frontend.CodeSiteNumericBinaryBit
import Q5Bounds.Q5.Lower.Frontend.CodeSiteNumericArithmeticHitBase

/-! # Equality answers from two term rows on the same numerical stack

The supplied sign determines the comparison bit in either direction.
Merge the two finite tables before adjoining the equality address.
-/
noncomputable section
namespace Q5Bounds.Frontend.SetProof.Prepared.Comparison.Root.Proof.Scan.Truth
open Q5Bounds.Q5.Lower
open LaverWA0 VonNeumannArithmetic CodeInduction
open SetArithmetic (rename three)
open Strong (Pf K pad carry ap get extra)
open Source.Forcing.Arithmetic.Test (pairF numeralF)
open GraphKit (depth)
open Search.Reflection.Operation.Forward.Joint (adjoinF)
open Row.MP.Tag (mapLit mapPair)
open private Line.rename_num Line.rename_pair
  from Q5Bounds.Q5.Lower.Frontend.CodeLineTheory
open private signBit from Q5Bounds.Q5.Lower.Frontend.CodeSiteNumericGateConstant
open private agreeSigned from Q5Bounds.Q5.Lower.Frontend.CodeSiteNumericBinaryBit
variable {n : Nat} {Γ : List (HF.Formula n)} {a u w t i x x' y z o r l W : Fin n}
  {G : HF.Formula 1} {s : Fin 6 → Fin n} {Λ : List (HF.Formula 0)}
attribute [local irreducible] combined Rest.rest

theorem comparisonBit (book : Tag.Supplied Γ G s Λ) (v : Bool) {P : HF.Formula n}
    (sm : depth P ≤ 500) (one : Pf Γ (numeralF i 1) 0)
    (bit : Pf Γ (numeralF o (truthTag v)) 0) (holds : Pf Γ (Row.Propositional.signed v P) 0) :
    Pf Γ (Row.Propositional.law (.eq o i) P) 130044 := by
  have rel := agreeSigned v (P:=.eq o i) (of_decide_eq_true rfl) sm
    (signBit book.basis book.ground v bit one) holds
  exact Tag.fromBi rel (of_decide_eq_true rfl) (sm.trans (by decide))

private theorem eqOnTable (book : Tag.Supplied Γ G s Λ) (reg : Registered Λ)
    (add : adjoinF ∈ Λ) (tag : Pf Γ (numeralF t 3) 0) (zero : Pf Γ (numeralF z 0) 0)
    (pr : Pf Γ (pairF t r a) 0) (mid : Pf Γ (pairF z l r) 0) (args : Pf Γ (pairF x x' l) 0)
    (na : Pf Γ (number a) 0) (ny : Pf Γ (number y) 0) (no : Pf Γ (number o) 0)
    (one : Pf Γ (numeralF i 1) 0)
    (rel : Pf Γ (Rest.Kind.eq.relation o u w i) 130044)
    (fw : Pf Γ (finite W) 0) (ok : Pf Γ (accepts (combined Rest.rest) W) 0)
    (left : Pf Γ (entryF 0 W x y u) 3436) (right : Pf Γ (entryF 0 W x' y w) 3436) :
    Pf Γ (CanHit (combined Rest.rest) 1 a y o) (133644+2^237) := by
  let ρ : Fin 11 → Fin n := Fin.cases a (Fin.cases r (Fin.cases l (Fin.cases t
    (Fin.cases i (Fin.cases z (Fin.cases o (Fin.cases y (three x' x W))))))))
  have input : Policy.Input .eq Γ ρ := by
    change Policy.assumptions Γ ρ 6 Rest.eqBody
    simp only [Rest.eqBody,Rest.guard,List.foldr,Rest.Guard.test,Policy.assumptions,
      Line.rename_num,Line.rename_pair]
    exact ⟨zero,one,tag,args,mid,pr,trivial⟩
  have out : Pf Γ (rename ρ Policy.eq.result) 133644 := by
    change Pf Γ (rename ρ (Rest.Kind.eq.two 10 9 8 7 6 4)) _
    rw [Rest.Kind.twoMap]
    exact twoResult .eq rel left right
  exact input.hit book reg.union add (W:=W) rfl na.arithmetic ny.arithmetic no.arithmetic
    fw ok out

theorem eqHit (book : Tag.Supplied Γ G s Λ) (reg : Registered Λ)
    (add : adjoinF ∈ Λ) (v : Bool)
    (tag : Pf Γ (numeralF t 3) 0) (zero : Pf Γ (numeralF z 0) 0)
    (pr : Pf Γ (pairF t r a) 0) (mid : Pf Γ (pairF z l r) 0) (args : Pf Γ (pairF x x' l) 0)
    (na : Pf Γ (number a) 0) (ny : Pf Γ (number y) 0) (no : Pf Γ (number o) 0)
    (_nu : Pf Γ (number u) 0) (_nw : Pf Γ (number w) 0)
    (one : Pf Γ (numeralF i 1) 0) (bit : Pf Γ (numeralF o (truthTag v)) 0)
    (holds : Pf Γ (Row.Propositional.signed v (.eq u w)) 0)
    (left : Pf Γ (CanHit (combined Rest.rest) 0 x y u) 0)
    (right : Pf Γ (CanHit (combined Rest.rest) 0 x' y w) 0) :
    Pf Γ (CanHit (combined Rest.rest) 1 a y o) (2^237+2^236) := by
  let L := (CanHit (combined Rest.rest) 1 a y o).imp .bot
  have j := Force.addContext Γ L
  have rel : Pf Γ (Rest.Kind.eq.relation o u w i) 130044 :=
    comparisonBit book v (P:=.eq u w) (of_decide_eq_true rfl) one bit holds
  have bad : Pf (L::Γ) .bot (2^237+140000) := by
    refine pad (withBothTerms (d:=133644+2^237+1) (book.map j) reg
      (extra L left) (extra L right) ?_) (by decide)
    intro m Δ f h W fw ok lt rt
    have e := Force.comp j h
    have rel' := carry e rel
    rw [relationMap] at rel'
    have out := eqOnTable (book.map e) reg add (mapLit e tag) (mapLit e zero)
      (mapPair e pr) (mapPair e mid) (mapPair e args)
      (Row.MP.numMap e na) (Row.MP.numMap e ny) (Row.MP.numMap e no)
      (mapLit e one) rel' fw ok lt rt
    have deny := carry h (get (Γ:=L::Γ) (p:=L) (d:=0) List.mem_cons_self)
    unfold L at deny
    rw [rename,canHitMap] at deny
    exact ap deny out
  have sm := canHitSize (Prefix.sizeGood.trans (by decide)) (k:=1) (by decide) a y o
  apply bad.impI.classical.enlarge _ (by decide)
  simp only [price,K,L,depth]; omega

end Q5Bounds.Frontend.SetProof.Prepared.Comparison.Root.Proof.Scan.Truth
end
