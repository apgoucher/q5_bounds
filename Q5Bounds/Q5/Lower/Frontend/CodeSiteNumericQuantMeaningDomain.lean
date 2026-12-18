import Q5Bounds.Q5.Lower.Frontend.CodeSiteNumericQuantMeaningHead
import Q5Bounds.Q5.Lower.Frontend.CodeSiteNumericNatural

/-! # The domain and body tests of the translated quantifier

At a live extension the emitted domain test reads the new head. The
body may use any ordered representative of the resulting assignment.
-/
noncomputable section
namespace Q5Bounds.Frontend.SetProof.Prepared.Comparison.Root.Proof.Scan.Truth
open Q5Bounds.Q5.Lower
open LaverWA0 VonNeumannArithmetic CodeInduction
open SetArithmetic (rename)
open Strong (Pf K pad carry ap get extra fit room)
open Source.Forcing.Arithmetic.Test (pairF numeralF)
open GraphKit (depth depth_rename depth_and depth_ex)
open Search.Reflection.Operation.Forward.Joint (adjoinF)
open Row.MP.Witness.Reach (Base)
open Row.MP (sat satDepth satMap numMap)
open Row.Rejection.Trail (Fits done)
open HistoryAgreement.Graph (Ground)
open GuardRewrite (Bi)
open Row.MP.Tag (mapPair mapLit)
open private Line.rename_number Line.rename_num Line.rename_pair Line.rename_and
  from Q5Bounds.Q5.Lower.Frontend.CodeLineTheory
variable {n m d e k : Nat} {Γ : List (HF.Formula n)} {Δ : List (HF.Formula m)}
  {g : Fin n → Fin m} {N H U D a b u v w t i j x y z o p q σ τ A S T h l c r : Fin n}
  {G : HF.Formula 1} {s : Fin 6 → Fin n} {Λ : List (HF.Formula 0)}
  {η : Nat → Fin n} {all value : Bool}
attribute [local irreducible] combined Rest.rest

open Q5Bounds.Choice.Relativize (rel)
open Index.Emit (Value domCode quantCode)
open private renameId from Q5Bounds.Q5.Lower.Frontend.CodeSetBlock
open private MatrixEval.RejectRoot.Numeric.Emit.arr MatrixEval.RejectRoot.Numeric.Emit.conj
  from Q5Bounds.Q5.Lower.RootMatch

theorem domainMeaning (B : Tag.Supplied Γ G s Λ) (add : adjoinF ∈ Λ)
    (live : Pf Γ (.mem σ (s 2)) 0) (arg : Pf Γ (.mem i (s 2)) 0)
    (ord : Pf Γ (ordered i σ τ) 0) (fresh : Pf Γ (.mem τ (s 2)) 0) :
    Meaning Γ (s 2) (s 3) τ η domCode (number i) (2^236+10) := by
  have h : Aligned Γ (s 2) (s 4) τ η (fun _ : Fin 1 => .lit 0)
      (fun _ => i) (2^234+40000) := by
    intro m Δ f e _ j v
    have o := carry e ord
    rw [Order.renameOrdered] at o
    exact pad (headValue (B.map e) add (carry e live) (carry e arg) o (carry e fresh)
      (v.num.enlarge (by decide) le_rfl) v.val) (by decide)
  have R := readPure B add fresh (number (0 : Fin 1)) h
  constructor
  intro m Δ f e b v _
  have t := R.read e v (of_decide_eq_true rfl)
  rw [Tag.renameRel] at t
  rw [Line.rename_number]
  exact (Tag.bridge t (Arithmetic.numberRead (B.ground.map e) (f i)).symm
    (by rw [satDepth];decide) (of_decide_eq_true rfl) (by rw [DecoderLookup.numberDepth];decide)).pad
    (by decide)

def quantified (all : Bool) (U D p σ : Fin n) : HF.Formula n :=
  let P := onHead U.succ D.succ p.succ σ.succ 0
  if all then each U ((number 0).imp P)
  else Least.refuteAll U (andF (number 0) P)

theorem quantifiedMap (f : Fin n → Fin m) :
    rename f (quantified all U D p σ) = quantified all (f U) (f D) (f p) (f σ) := by
  cases all <;>
    simp only [quantified,each,Least.refuteAll,GuardRewrite.neg,↓reduceIte,
      Bool.false_eq_true,rename,Line.rename_number,Line.rename_and,onHeadMap] <;> rfl

theorem quantifiedSize (all : Bool) (U D p σ : Fin n) :
    depth (quantified all U D p σ) ≤ 220 := by
  have h := onHeadSize U.succ D.succ p.succ σ.succ 0
  cases all <;>
    simp only [quantified,each,Least.refuteAll,GuardRewrite.neg,↓reduceIte,
      Bool.false_eq_true,depth,depth_and,DecoderLookup.numberDepth] <;> omega

theorem quantMeaning (all : Bool) (B : Tag.Supplied Γ G s Λ) (add : adjoinF ∈ Λ)
    (live : Pf Γ (.mem σ (s 2)) 0) :
    Meaning Γ (s 2) (s 3) σ η (quantCode all)
      (quantified all (s 2) (s 3) (η 18) σ) (2^236+20000) := by
  let P := onHead (s 2).succ (s 3).succ (η 18).succ σ.succ 0
  cases all
  · refine (meaningSome (η:=η) (d:=2^236+5000)
      (α:=MatrixEval.RejectRoot.Numeric.Emit.conj domCode (.var 18))
      B live (andF (number 0) P) ?_).raise (by decide)
    intro m Δ f e i τ arg ord fresh
    unfold P
    rw [Line.rename_and,Line.rename_number,onHeadMap]
    exact (meaningAnd (B.map e) fresh (domainMeaning (B.map e) add (carry e live) arg ord fresh)
      (headMeaning (B.map e) ord)).raise (by decide)
  · refine (meaningAll (η:=η) (d:=2^236+5000)
      (α:=MatrixEval.RejectRoot.Numeric.Emit.arr domCode (.var 18))
      B live ((number 0).imp P) ?_).raise (by decide)
    intro m Δ f e i τ arg ord fresh
    unfold P
    rw [rename,Line.rename_number,onHeadMap]
    exact (Meaning.arrow (B.map e).basis (B.map e).ground fresh
      (domainMeaning (B.map e) add (carry e live) arg ord fresh)
      (headMeaning (B.map e) ord)).raise (by decide)

theorem quantStatus (all : Bool) (B : Tag.Supplied Γ G s Λ) (add : adjoinF ∈ Λ)
    (live : Pf Γ (.mem σ (s 2)) 0)
    (v : Value Γ (s 2) η (quantCode all) x) (eq : Pf Γ (.eq x p) (2^228)) :
    Bi Γ (sat (s 2) (s 3) p σ) (quantified all (s 2) (s 3) (η 18) σ) K (2^236+20020) := by
  have t := (quantMeaning (η:=η) all B add live).read (Force.sameContext Γ) v
    ((quantifiedSize ..).trans (by decide))
  rw [renameId] at t
  have l := satCong (D:=s 3) (U:=s 2) (σ:=σ) B.basis (pad eq (by decide))
  exact (Tag.bridge l.symm t (by rw [satDepth];decide)
    (by rw [satDepth];decide) ((quantifiedSize ..).trans (by decide))).pad (by decide)

end Q5Bounds.Frontend.SetProof.Prepared.Comparison.Root.Proof.Scan.Truth
end
