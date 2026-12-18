import Q5Bounds.Q5.Lower.Frontend.CodeRowBinderAlignGraph
import Q5Bounds.Q5.Lower.Frontend.CodeRowBinderAlignVariable
import Q5Bounds.Q5.Lower.Frontend.CodeRowTermUnique

/-! # Uniqueness of the transferred value

The two occurrences of the predecessor and its tagged code can come
from different existential witnesses. Identify both before applying
uniqueness of a variable lookup in the old term table.
-/
noncomputable section
namespace Q5Bounds.Frontend.SetProof.Row.Unary.Alignment
open Q5Bounds.Q5.Lower
open Q5Bounds.Choice.SetForcing.Certificate (tripleF)
open LaverWA0 VonNeumannArithmetic
open CodeInduction
open SetArithmetic (rename two three)
open GraphKit (depth depth_and depth_ex depth_rename)
open Strong (Pf K get pad extra carry fit room ap bind)
open HistoryAgreement.Graph (Ground)
open DecoderLookup (orderedDepth)
open private Line.rename_and Line.rename_ex Line.rename_comp
  from Q5Bounds.Q5.Lower.Frontend.CodeLineTheory
variable {n m d e : Nat} {Γ : List (HF.Formula n)}
    {f : Fin n → Fin m} {p q : HF.Formula n} {R : HF.Formula (n+2)} {formula : Bool}
    {U D a b c i j r s x y u v L T w z N t l h : Fin n}

open Propositional (law)
open MP (sat satMap satDepth)
open Rejection.Term (tripleMap)
open Source.Forcing.Arithmetic.Test (tagged numeralF pairF)
open MP.Witness.Reach (Base)
open DecoderLookup (entryDepth iffF iffDepth)
open Rejection.Trail (Fits done)
open private Line.rename_num Line.rename_pair Line.rename_number
  from Q5Bounds.Q5.Lower.Frontend.CodeLineTheory
variable {Δ : List (HF.Formula m)} {P : HF.Formula n}

private theorem absurdSucc (A : Base Γ) (p : Pf Γ (empty i) 24)
    (u : Pf Γ (successor j i) 0) (size : depth P ≤ 300) :
    Pf Γ P 640 := by
  have n := AddAdvance.selfMember (A.facts.data.basis.env.push (successor j i))
    (a:=j) (b:=i) (AddSeed.get List.mem_cons_self)
  have m := (n.enlarge (show AddSeed.K ≤ Strong.K by decide) le_rfl).inlineProof u
  have e : Pf Γ ((HF.Formula.mem j i).imp .bot) 26 :=
    (p.allE j).enlarge (of_decide_eq_true rfl) le_rfl
  apply (extra (P.imp .bot) (ap e m)).impI.classical.enlarge _ (by decide)
  simp only [price,depth,Strong.K]; omega

theorem atZero (A : Base Γ) (zero : Pf Γ (empty i) 24)
    (p : Pf Γ (shiftValue T t h i x) 0) : Pf Γ (.eq x h) 1040 := by
  refine shiftCases (d:=640) p (of_decide_eq_true rfl) ?_ ?_
  · have a : Pf (andF (empty i) (.eq x h)::Γ) (andF (empty i) (.eq x h)) 0 :=
      get List.mem_cons_self
    exact pad (a.right (of_decide_eq_true rfl)) (by decide)
  intro m Δ f k j c _ u _ _
  exact absurdSucc (A.map k) (carry k zero) u (of_decide_eq_true rfl)

theorem atNext (A : Base Γ) (succ : Pf Γ (successor j i) 0)
    (code : Pf Γ (tagged 1 c j) 0)
    (p : Pf Γ (shiftValue T t h i x) 0) :
    Pf Γ (tripleF T c t x) 520400 := by
  refine shiftCases (d:=520000) p (of_decide_eq_true rfl) ?_ ?_
  · let P := andF (empty i) (.eq x h)
    have a : Pf (P::Γ) P 0 := get List.mem_cons_self
    exact pad (absurdSucc (A.map (Force.addContext Γ P)) (a.left (of_decide_eq_true rfl))
      (extra P succ) (of_decide_eq_true rfl)) (by decide)
  intro m Δ f k j' c' _ u tag r
  have B := A.map k
  have s := Rejection.Flag.samePred B (pad u (by decide)) (pad (carry k succ) (by decide))
  exact moveCode B r (freeCodeSame B tag (MP.Tag.mapTag k code) s)

theorem shiftUnique (A : Base Γ) (G : Ground Γ U)
    (terms : Pf Γ (rename (two U T) Line.termsF) 8192)
    (live : Pf Γ (.mem t U) 8192)
    (p : Pf Γ (shiftValue T t h i x) 0)
    (q : Pf Γ (shiftValue T t h i y) 0) : Pf Γ (.eq x y) (2^234) := by
  refine pad (shiftCases (P:=.eq x y) (d:=2^233) p (of_decide_eq_true rfl) ?_ ?_) (by decide)
  · let Z := andF (empty i) (.eq x h)
    have a : Pf (Z::Γ) Z 0 := get List.mem_cons_self
    have B := A.map (Force.addContext Γ Z)
    have b := atZero B (a.left (of_decide_eq_true rfl)) (extra Z q)
    exact pad (Order.AtRank.trans (by decide) B.eq (a.right (of_decide_eq_true rfl))
      (Order.AtRank.symm (by decide) B.eq b)) (by decide)
  intro m Δ f k j c _ u tag r
  have yval := carry k q
  rw [shiftValueMap] at yval
  have v := atNext (A.map k) u tag yval
  let C := number c
  let Z := tripleF (f T) c (f t) (f y)
  have w := Force.comp k (Force.comp (Force.addContext Δ C) (Force.addContext (C::Δ) Z))
  have l := carry w terms
  rw [Line.rename_comp,SetArithmetic.two_map] at l
  have e := Rejection.Term.variableUnique (A.map w) (G.map w) l (carry w live)
    (a:=c) (get (.tail _ List.mem_cons_self)) (extra Z (extra C tag)) (by decide)
    (extra Z (extra C r)) (x:=f y) (get List.mem_cons_self)
  exact pad ((e.inlineProof (extra C v)).inlineProof (freeCodeNumber tag)) (by decide)

end Q5Bounds.Frontend.SetProof.Row.Unary.Alignment
