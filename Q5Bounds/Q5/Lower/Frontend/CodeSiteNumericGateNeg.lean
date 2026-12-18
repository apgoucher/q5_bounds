import Q5Bounds.Q5.Lower.Frontend.CodeSiteNumericGateChildHit

/-! # Adding one negation to the actual answer table of its child -/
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

open private signBit explode from Q5Bounds.Q5.Lower.Frontend.CodeSiteNumericGateConstant
open private negBody from Q5Bounds.Q5.Lower.Frontend.CodeSitePositiveBooleanNeg
open private Line.rename_and Line.rename_ex from Q5Bounds.Q5.Lower.Frontend.CodeLineTheory

private theorem negBits (A : Base Γ) (G : Ground Γ U) (v : Bool)
    (one : Pf Γ (numeralF i 1) 0) (bit : Pf Γ (numeralF o (truthTag v)) 0)
    (child : Pf Γ (numeralF c (truthTag (!v))) 0) :
    Pf Γ (law (.eq o i) ((HF.Formula.eq c i).imp .bot)) 140000 := by
  let P := HF.Formula.eq o i
  let R := (HF.Formula.eq c i).imp .bot
  have out := signBit A G v bit one
  have src := signBit A G (!v) child one
  cases v with
  | true =>
    have l : Fits Γ (P.imp R) 130002 := (done (extra P (show Pf Γ R 130000 from src))).imp
    have r : Fits Γ (R.imp P) 130002 := (done (extra R (show Pf Γ P 130000 from out))).imp
    exact pad (l.and r (of_decide_eq_true rfl)) (by decide)
  | false =>
    have n : Pf Γ (P.imp .bot) 130000 := out
    have m : Pf Γ (.eq c i) 130000 := src
    have f := ap (extra P n) (get (d:=0) List.mem_cons_self)
    have g := ap (get (p:=R) (d:=0) List.mem_cons_self) (extra R m)
    have l : Fits Γ (P.imp R) 130013 := (explode (P:=R) f).imp
    have r : Fits Γ (R.imp P) 130013 := (explode (P:=P) g).imp
    exact pad (l.and r (of_decide_eq_true rfl)) (by decide)

private theorem negOnTable (book : Tag.Supplied Γ G s Λ) (reg : Registered Λ)
    (add : adjoinF ∈ Λ) (v : Bool) (tag : Pf Γ (numeralF t 4) 0)
    (pr : Pf Γ (pairF t x a) 0) (na : Pf Γ (number a) 0)
    (ny : Pf Γ (number y) 0) (no : Pf Γ (number o) 0)
    (one : Pf Γ (numeralF i 1) 0) (bit : Pf Γ (numeralF o (truthTag v)) 0)
    (child : Pf Γ (numeralF c (truthTag (!v))) 0)
    (fw : Pf Γ (finite W) 24) (ok : Pf Γ (accepts (combined Rest.rest) W) 24)
    (row : Pf Γ (entryF 1 W x y c) 36) :
    Pf Γ (CanHit (combined Rest.rest) 1 a y o) (140036+2^237) := by
  let ρ : Fin 7 → Fin n := Fin.cases i (Fin.cases o (Fin.cases y
    (Fin.cases a (three x t W))))
  have input : Policy.Input .neg Γ ρ := by
    change Policy.assumptions Γ ρ 3 negBody
    simp only [negBody,Policy.assumptions,Line.rename_num,Line.rename_pair]
    exact ⟨one,tag,pr,trivial⟩
  have out : Pf Γ (rename ρ Policy.neg.result) 140036 := by
    have h := negBits book.basis book.ground v one bit child
    change Pf Γ (rename ρ (negResult 6 4 2 1 0)) 140036
    rw [show rename ρ (negResult 6 4 2 1 0) = negResult W x y o i from by
      rw [negResult,Line.rename_ex,Line.rename_and,entryMap];rfl]
    have sm := entrySize (k:=1) (by decide) W.succ x.succ y.succ 0
    unfold negResult
    refine Fits.some (d:=140024) c ?_ (by
      rw [depth_ex,depth_and]
      have l : depth (law (.eq o.succ i.succ) ((HF.Formula.eq 0 i.succ).imp .bot)) ≤ 30 :=
        of_decide_eq_true rfl
      omega)
    rw [Line.rename_and,entryMap]
    exact (done row).and (done h)
  exact input.hit book reg.union add (W:=W) rfl na.arithmetic ny.arithmetic no.arithmetic fw ok out

theorem negHit (book : Tag.Supplied Γ G s Λ) (reg : Registered Λ)
    (add : adjoinF ∈ Λ) (v : Bool) (tag : Pf Γ (numeralF t 4) 0)
    (pr : Pf Γ (pairF t x a) 0) (na : Pf Γ (number a) 0)
    (ny : Pf Γ (number y) 0) (no : Pf Γ (number o) 0)
    (one : Pf Γ (numeralF i 1) 0) (bit : Pf Γ (numeralF o (truthTag v)) 0)
    (child : Pf Γ (numeralF c (truthTag (!v))) 0)
    (hit : Pf Γ (CanHit (combined Rest.rest) 1 x y c) d) :
    Pf Γ (CanHit (combined Rest.rest) 1 a y o) (d+2^237+141000) := by
  let L := (CanHit (combined Rest.rest) 1 a y o).imp .bot
  let j := Force.addContext Γ L
  have bad : Pf (L::Γ) .bot (d+(140037+2^237)+200) := by
    refine withHit (d:=140037+2^237) (by decide : 1 ≤ 1) (extra L hit) ?_
    intro m Δ f e W fw ok row
    have u := Force.comp j e
    have val := negOnTable (book.map u) reg add v (Row.MP.Tag.mapLit u tag)
      (Row.MP.Tag.mapPair u pr) (carry u na) (carry u ny) (carry u no)
      (Row.MP.Tag.mapLit u one) (Row.MP.Tag.mapLit u bit) (Row.MP.Tag.mapLit u child)
      fw ok row
    have n := carry e (get (Γ:=L::Γ) (p:=L) (d:=0) List.mem_cons_self)
    unfold L at n
    rw [rename,canHitMap] at n
    exact ap n val
  have sm := canHitSize (Prefix.sizeGood.trans (by decide)) (k:=1) (by decide) a y o
  apply bad.impI.classical.enlarge _ (by omega)
  simp only [price,K,L,depth];omega

end Q5Bounds.Frontend.SetProof.Prepared.Comparison.Root.Proof.Scan.Truth
end

