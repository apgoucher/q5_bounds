import Q5Bounds.Q5.Lower.Frontend.CodeRowReportBounds

/-! # The exact witnesses for the seven bounded MP quantifiers

A badMP comparison quantifies the two components of the main header,
the context, conclusion and payload of the left child, and the head
and payload of the right child. All seven come from the already
decoded row. The right header cannot satisfy the last equality.
-/

noncomputable section
namespace Q5Bounds.Frontend.SetProof.Row.Rejection.Probe
open Q5Bounds.Q5.Lower
open LaverWA0 VonNeumannArithmetic
open CodeInduction
open MatrixEval (P Arg shift)
open MatrixEval.RejectPath
open MatrixEval.Limited (assign top)
open Item1IntrinsicQuantified (N)
open SetArithmetic (rename two three)
open GraphKit (depth depth_and depth_rename depth_ex)
open private Line.rename_ex Line.rename_and Line.rename_comp Line.rename_number Line.rename_num
  from Q5Bounds.Q5.Lower.Frontend.CodeLineTheory
variable {n m d e : Nat} {Γ : List (HF.Formula n)} {Δ : List (HF.Formula m)}
  {f : Fin n → Fin m} {x y i j u v a b c k l z p q r s t w o L Z X D M h : Fin n}

open DecoderArithmetic
open AddSeed (Pf get ap extra pad K)
open Values (carry room fit)
open Source.Forcing.Arithmetic.Test (numeralF)
open private Line.rename_plus from Q5Bounds.Q5.Lower.Frontend.CodeLineTheory
open private Unpair.plusDepth from Q5Bounds.Q5.Lower.Frontend.CodeDecoderUnpairIntro

open Source.Forcing.Arithmetic.Test (pairF)
open MP.Witness.Reach (Base)
open MP.Witness.Mismatch (denied)
open Trail (Small)
open private Line.rename_pair from Q5Bounds.Q5.Lower.Frontend.CodeLineTheory

variable {H J G R U A B : Fin n}

structure Trees (Γ : List (HF.Formula n)) (h v U A J B p G q H r s : Fin n) : Prop where
  head : Parts Γ U A h
  top : Parts Γ r s v
  left : Parts Γ H p r
  first : Parts Γ J B H
  right : Parts Γ G q s

structure Limits (Γ : List (HF.Formula n)) (L U A J B p G q : Fin n) : Prop where
  index : Small Γ L U (2^230)
  result : Small Γ L A (2^230)
  leftIndex : Small Γ L J (2^230)
  hypothesis : Small Γ L B (2^230)
  leftPayload : Small Γ L p (2^230)
  rightHead : Small Γ L G (2^230)
  rightPayload : Small Γ L q (2^230)

theorem Trees.limits (a : Trees Γ h v U A J B p G q H r s)
    (c : Base Γ) (nl : Pf Γ (number L) 0)
    (nh : Pf Γ (number h) 48) (nv : Pf Γ (number v) 48)
    (lh : Pf Γ (.mem h L) 0) (lv : Pf Γ (.mem v L) 0) :
    Limits Γ L U A J B p G q := by
  have t := a.head.below c nl nh lh
  have o := a.top.below c nl nv lv
  have l := a.left.below c nl a.top.left o.1
  have d := a.first.below c nl a.left.left l.1
  have w := a.right.below c nl a.top.right o.2
  exact ⟨smallOf c nl a.head.left t.1 (by decide),smallOf c nl a.head.right t.2 (by decide),
    smallOf c nl a.first.left d.1 (by decide),smallOf c nl a.first.right d.2 (by decide),
    smallOf c nl a.left.right l.2 (by decide),smallOf c nl a.right.left w.1 (by decide),
    smallOf c nl a.right.right w.2 (by decide)⟩

/-- The scanner, number guards, all witnesses, and impossible comparison
have been separated from compiling the local expression. -/
def LocalMP :=
  ∀ {n : Nat} {Γ : List (HF.Formula n)} {L Z X l D M i h k v U A J B p G q H r s r'₁ r'₂ : Fin n},
    Base Γ → LineData Γ X r'₁ r'₂ i h k v →
    Bounded Γ L X i h k v → Pf Γ (numeralF k 28) 20000 →
    Trees Γ h v U A J B p G q H r s → Limits Γ L U A J B p G q →
    MP.Witness.Mismatch.Failure Γ G B A →
    Strong.Pf Γ (bad badMP L Z X l D M i h k v) (2^238)

namespace Decoded
open MP.Witness (base into one twoL threeL fourR allRows lastMap)
open MP.Witness.Mismatch (index)

theorem basis : Base base := ⟨MP.Witness.arithmetic.1, fun _ h => MP.Witness.closedIn h⟩

theorem line : LineData base 12 16 7 11 6 5 4 := by
  constructor
  · exact get (List.mem_cons_self)
  · exact get (.tail _ (List.mem_cons_self))
  · exact get (.tail _ (.tail _ (List.mem_cons_self)))
  · exact get (.tail _ (.tail _ (.tail _ (List.mem_cons_self))))
  · exact get (.tail _ (.tail _ (.tail _ (.tail _ (List.mem_cons_self)))))
  · exact get (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (List.mem_cons_self))))))
  · exact get (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (List.mem_cons_self)))))))
  · exact get (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (List.mem_cons_self))))))))
  · exact get (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (List.mem_cons_self)))))))))
  · exact get (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (List.mem_cons_self))))))))))

theorem travel : Force.extend lastMap base denied := by
  have h := Force.comp (into base 4) (Force.comp (into one 1)
    (Force.comp (into twoL 1) (Force.comp (into threeL 4)
      (Force.comp (into fourR 1) (Force.addContext allRows ((MP.readImp 24 0 4 20).imp .bot))))))
  exact h

theorem mpLine : LineData denied 22 26 17 21 16 15 14 := line.map travel

theorem mpBase : Base denied := basis.map travel

theorem mpTag : Pf denied (numeralF 15 28) 20000 := by
  have a : Pf base (numeralF 3 28) 0 :=
    get ( .tail _ ( .tail _ ( .tail _ ( .tail _ ( .tail _ ( .tail _ ( .tail _ ( .tail _ ( .tail _ ( .tail _ (List.mem_cons_self)))))))))))
  have b : Pf base (.eq 5 3) 0 :=
    get ( .tail _ ( .tail _ ( .tail _ ( .tail _ ( .tail _ ( .tail _ ( .tail _ ( .tail _ ( .tail _ ( .tail _ ( .tail _ (List.mem_cons_self))))))))))))
  have c := carry travel (tag28 basis a b)
  rw [Line.rename_num] at c
  exact c

theorem mpIndex : Pf denied (index 16 20) (2^227) := by
  have a := carry travel MP.Witness.Mismatch.header
  rw [MP.Witness.Mismatch.indexMap] at a
  exact a

theorem mpConclusion : Pf denied (number 20) 48 := by
  have a : Pf base (number 10) 48 :=
    get ( .tail _ ( .tail _ ( .tail _ ( .tail _ ( .tail _ ( .tail _ ( .tail _ ( .tail _ ( .tail _ ( .tail _ ( .tail _ ( .tail _ (List.mem_cons_self)))))))))))))
  exact Values.num travel a

theorem top : Parts denied 9 8 14 := by
  have i := Force.comp (into one 1) (Force.comp (into twoL 1)
    (Force.comp (into threeL 4) (Force.comp (into fourR 1)
      (Force.addContext allRows ((MP.readImp 24 0 4 20).imp .bot)))))
  exact (Parts.atFork base 4).map i

theorem left : Parts denied 7 6 9 := by
  have i := Force.comp (into twoL 1) (Force.comp (into threeL 4)
    (Force.comp (into fourR 1) (Force.addContext allRows ((MP.readImp 24 0 4 20).imp .bot))))
  exact (Parts.atFork one 1).map i

theorem first : Parts denied 5 4 7 := by
  have i := Force.comp (into threeL 4)
    (Force.comp (into fourR 1) (Force.addContext allRows ((MP.readImp 24 0 4 20).imp .bot)))
  exact (Parts.atFork twoL 1).map i

theorem right : Parts denied 3 2 8 := by
  have i := Force.comp (into fourR 1)
    (Force.addContext allRows ((MP.readImp 24 0 4 20).imp .bot))
  exact (Parts.atFork threeL 4).map i

end Decoded

end Q5Bounds.Frontend.SetProof.Row.Rejection.Probe
end
