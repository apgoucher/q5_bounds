import Q5Bounds.Q5.Lower.Frontend.CodeSiteNumericEqHit
import Q5Bounds.Q5.Lower.Frontend.CodeSiteNumericLessCode
import Q5Bounds.Q5.Lower.Frontend.CodeSiteNumericArithmeticHit

/-! # A strict comparison on the stack with one dummy head

The zero used for the dummy head need not be the representative inside
the code. Rewrite just the stack pairing before instantiating the law.
-/
noncomputable section
namespace Q5Bounds.Frontend.SetProof.Prepared.Comparison.Root.Proof.Scan.Truth
open Q5Bounds.Q5.Lower
open LaverWA0 VonNeumannArithmetic CodeInduction
open SetArithmetic (rename)
open Strong (Pf K pad carry ap get extra)
open Source.Forcing.Arithmetic.Test (pairF numeralF)
open GraphKit (depth)
open Search.Reflection.Operation.Forward.Joint (adjoinF)
open Row.MP.Tag (mapLit mapPair)
open private Line.rename_num Line.rename_pair
  from Q5Bounds.Q5.Lower.Frontend.CodeLineTheory
variable {n : Nat} {Γ : List (HF.Formula n)} {a b u w x x' y z z' o W : Fin n}
  {G : HF.Formula 1} {s : Fin 6 → Fin n} {Λ : List (HF.Formula 0)}
attribute [local irreducible] combined Rest.rest

private theorem ltOnTable (book : Tag.Supplied Γ G s Λ) (reg : Registered Λ)
    (add : adjoinF ∈ Λ) (v : Bool) (code : LessCode Γ x x' a)
    (zero : Pf Γ (numeralF z 0) 0) (push : Pf Γ (pairF z y b) 0)
    (na : Pf Γ (number a) 0) (ny : Pf Γ (number y) 0) (no : Pf Γ (number o) 0)
    (bit : Pf Γ (numeralF o (truthTag v)) 0) (holds : Pf Γ (Row.Propositional.signed v (.mem u w)) 0)
    (fw : Pf Γ (finite W) 0) (ok : Pf Γ (accepts (combined Rest.rest) W) 0)
    (left : Pf Γ (entryF 0 W x b u) 3436) (right : Pf Γ (entryF 0 W x' b w) 3436) :
    Pf Γ (CanHit (combined Rest.rest) 1 a y o) (133644+2^237+2^229) := by
  obtain ⟨z',i,two,three',ten,p13,p12,p11,p10,p9,p8,p7,p6,p5,p4,p3,p2,
    zero',one,t2,t3,t10,h13,h12,h11,h10,h9,h8,h7,h6,h5,h4,h3,h2,h1⟩ := code
  let ρ : Fin 24 → Fin n := fun j => match j.val with
    | 0 => b | 1 => a | 2 => p2 | 3 => p3 | 4 => p4 | 5 => p5
    | 6 => p6 | 7 => p7 | 8 => p8 | 9 => p9 | 10 => p10 | 11 => p11
    | 12 => p12 | 13 => p13 | 14 => ten | 15 => three' | 16 => two
    | 17 => i | 18 => z' | 19 => o | 20 => y | 21 => x' | 22 => x | _ => W
  let P := pairF z' y b
  have input : Policy.Input .lt (P::Γ) ρ := by
    change Policy.assumptions (P::Γ) ρ 19 Rest.ltBody
    simp only [Rest.ltBody,Rest.orderTree,List.cons_append,List.nil_append,Rest.guard,
      List.foldr,Rest.Guard.test,Policy.assumptions,Line.rename_num,Line.rename_pair]
    exact ⟨extra P zero',extra P one,extra P t2,extra P t3,extra P t10,
      extra P h13,extra P h12,extra P h11,extra P h10,extra P h9,extra P h8,extra P h7,
      extra P h6,extra P h5,extra P h4,extra P h3,extra P h2,extra P h1,
      get List.mem_cons_self,trivial⟩
  have rel : Pf Γ (Rest.Kind.lt.relation o u w i) 130044 :=
    comparisonBit book v (P:=.mem u w) (of_decide_eq_true rfl) one bit holds
  have out : Pf Γ (rename ρ Policy.lt.result) 133644 := by
    change Pf Γ (rename ρ (Rest.Kind.lt.two 23 22 21 0 19 17)) _
    rw [Rest.Kind.twoMap]
    exact twoResult .lt rel left right
  have hit := input.hit (book.map (Force.addContext Γ P)) reg.union add (W:=W) rfl
    (extra P na).arithmetic (extra P ny).arithmetic (extra P no).arithmetic
    (extra P fw) (extra P ok) (extra P out)
  exact hit.inlineProof (changePairTag book.basis (by decide : 0 ≤ 31) zero zero' push)

theorem ltHit (book : Tag.Supplied Γ G s Λ) (reg : Registered Λ) (add : adjoinF ∈ Λ)
    (v : Bool) (code : LessCode Γ x x' a) (zero : Pf Γ (numeralF z 0) 0)
    (push : Pf Γ (pairF z y b) 0)
    (na : Pf Γ (number a) 0) (ny : Pf Γ (number y) 0) (no : Pf Γ (number o) 0)
    (bit : Pf Γ (numeralF o (truthTag v)) 0)
    (holds : Pf Γ (Row.Propositional.signed v (.mem u w)) 0)
    (left : Pf Γ (CanHit (combined Rest.rest) 0 x b u) 0)
    (right : Pf Γ (CanHit (combined Rest.rest) 0 x' b w) 0) :
    Pf Γ (CanHit (combined Rest.rest) 1 a y o) (2^237+2^236) := by
  let L := (CanHit (combined Rest.rest) 1 a y o).imp .bot
  have j := Force.addContext Γ L
  have bad : Pf (L::Γ) .bot (2^237+2^229+140000) := by
    refine pad (withBothTerms (d:=133644+2^237+2^229+1) (book.map j) reg
      (extra L left) (extra L right) ?_) (by decide)
    intro m Δ f h W fw ok lt rt
    have e := Force.comp j h
    have holds' : Pf Δ (Row.Propositional.signed v (.mem (f u) (f w))) 0 := by
      cases v <;> exact carry e holds
    have out := ltOnTable (book.map e) reg add v (code.map e) (mapLit e zero)
      (mapPair e push) (Row.MP.numMap e na) (Row.MP.numMap e ny) (Row.MP.numMap e no)
      (mapLit e bit) holds' fw ok lt rt
    have deny := carry h (get (Γ:=L::Γ) (p:=L) (d:=0) List.mem_cons_self)
    unfold L at deny
    rw [rename,canHitMap] at deny
    exact ap deny out
  have sm := canHitSize (Prefix.sizeGood.trans (by decide)) (k:=1) (by decide) a y o
  apply bad.impI.classical.enlarge _ (by decide)
  simp only [price,K,L,depth]; omega

end Q5Bounds.Frontend.SetProof.Prepared.Comparison.Root.Proof.Scan.Truth
end
