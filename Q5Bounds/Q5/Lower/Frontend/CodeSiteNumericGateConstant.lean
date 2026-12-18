import Q5Bounds.Q5.Lower.Frontend.CodeSiteNumericProjectAllocate
import Q5Bounds.Q5.Lower.Frontend.CodeSiteNumericProfile
import Q5Bounds.Q5.Lower.Frontend.CodeSiteNumericEmpty
import Q5Bounds.Q5.Lower.Frontend.CodeRowGateUnaryRead

/-! # The answer table for a constant, at the supplied stack and bit -/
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

open private Row.Rejection.Probe.Calc.literalChoice
  from Q5Bounds.Q5.Lower.Frontend.CodeRowTableTreeEval
open private constBody from Q5Bounds.Q5.Lower.Frontend.CodeSitePositiveProofConstant

private theorem signBit (A : Base Γ) (G : Ground Γ U) (v : Bool)
    (bit : Pf Γ (numeralF o (truthTag v)) 0) (one : Pf Γ (numeralF i 1) 0) :
    Pf Γ (sign v o i) 130000 := by
  cases v with
  | true => exact pad (Policy.sameLit A (by decide : 1 ≤ 31) bit one) (by decide)
  | false =>
    let P := HF.Formula.eq o i
    have c := (Row.Rejection.Gate.baseContext A G).map (Force.addContext Γ P)
    have w := Row.MP.Tag.conflict (l:=0) (k:=1) c (by decide) (by decide) (by decide)
      (get (Γ:=P::Γ) (p:=P) (d:=0) List.mem_cons_self)
      (pad (extra P bit) (by decide)) (pad (extra P one) (by decide))
    exact w.impI.enlarge (of_decide_eq_true rfl) (by decide)

private theorem writeBit (book : Tag.Supplied Γ G s Λ) (reg : Registered Λ)
    (add : adjoinF ∈ Λ) (v : Bool) (tag : Pf Γ (numeralF t (truthTag v)) 0)
    (zero : Pf Γ (numeralF w 0) 0) (pr : Pf Γ (pairF t w x) 0)
    (nx : Pf Γ (number x) 0) (ny : Pf Γ (number y) 0) (no : Pf Γ (number o) 0)
    (bit : Pf Γ (numeralF o (truthTag v)) 0) (one : Pf Γ (numeralF i 1) 0) :
    Pf Γ (CanHit (combined Rest.rest) 1 x y o) (130000+2^237) := by
  let ρ : Fin 7 → Fin n := Fin.cases o (Fin.cases y (Fin.cases x
    (Fin.cases t (three i w w))))
  have input : Policy.Input (.constant v) Γ ρ := by
    change Policy.assumptions Γ ρ 4 (constBody v)
    simp only [constBody, Policy.assumptions, Line.rename_num, Line.rename_pair]
    exact ⟨zero,one,tag,pr,trivial⟩
  have out : Pf Γ (rename ρ (Policy.constant v).result) 130000 := by
    change Pf Γ (rename ρ (sign v 0 4)) 130000
    have e := signBit book.basis book.ground v bit one
    cases v <;> exact e
  have ew : Pf Γ (empty w) 0 := by rw [numeralF] at zero;exact zero
  have nw := (book.ground.env.zero ew.arithmetic).enlarge (show AddSeed.K ≤ K by decide)
    (by decide : 160 ≤ 512)
  have fw := pad (finiteEmpty nw) (show 600 ≤ 40024 by decide)
  exact input.hit book reg.union add (W:=w) rfl nx.arithmetic ny.arithmetic no.arithmetic
    fw (acceptEmpty (pad ew (by decide))) out

theorem constantHit (book : Tag.Supplied Γ G s Λ) (reg : Registered Λ)
    (add : adjoinF ∈ Λ) (v : Bool) (tag : Pf Γ (numeralF t (truthTag v)) 0)
    (zero : Pf Γ (numeralF w 0) 0) (pr : Pf Γ (pairF t w x) 0)
    (nx : Pf Γ (number x) 0) (ny : Pf Γ (number y) 0) (no : Pf Γ (number o) 0)
    (bit : Pf Γ (numeralF o (truthTag v)) 0) :
    Pf Γ (CanHit (combined Rest.rest) 1 x y o) (2^237+140000) := by
  let P := (CanHit (combined Rest.rest) 1 x y o).imp .bot
  let e := Force.addContext Γ P
  have out : Pf (P::Γ) .bot (130001+2^237+2000*1+3300) := by
    refine Row.Rejection.Probe.Calc.literalChoice (j:=1) (book.basis.map e) (by decide) ?_
    intro m Δ f a i _ one
    have ext := Force.comp e a
    have hit := writeBit (book.map ext) reg add v (Row.MP.Tag.mapLit ext tag)
      (Row.MP.Tag.mapLit ext zero) (Row.MP.Tag.mapPair ext pr)
      (carry ext nx) (carry ext ny) (carry ext no) (Row.MP.Tag.mapLit ext bit)
      (one.enlarge (show AddSeed.K ≤ K by decide) le_rfl)
    have deny := carry a (get (Γ:=P::Γ) (p:=P) (d:=0) List.mem_cons_self)
    unfold P at deny
    rw [rename,canHitMap] at deny
    exact ap deny hit
  have sz := canHitSize (Prefix.sizeGood.trans (by decide)) (k:=1) (by decide) x y o
  apply out.impI.classical.enlarge _ (by decide)
  simp only [price,K,P,depth];omega

private theorem explode {P : HF.Formula n} (bad : Pf Γ .bot d) :
    Fits Γ P (d+10) := by
  intro sm
  apply (extra (P.imp .bot) bad).impI.classical.enlarge _ (by omega)
  simp only [price,K,depth];omega

theorem constantValue (book : Tag.Supplied Γ G s Λ) (reg : Registered Λ)
    (add : adjoinF ∈ Λ) (v : Bool) (tag : Pf Γ (numeralF t (truthTag v)) 0)
    (zero : Pf Γ (numeralF w 0) 0) (pr : Pf Γ (pairF t w x) 0)
    (nx : Pf Γ (number x) 0) (ny : Pf Γ (number y) 0) (no : Pf Γ (number o) 0)
    (status : Pf Γ (Row.Propositional.signed v (sat U D b σ)) (2^235)) :
    Pf Γ (signed (combined Rest.rest) U D x b σ y o) (2^238) := by
  let B := numeralF o (truthTag v)
  let R := CanHit (combined Rest.rest) 1 x y o
  let S := sat U D b σ
  let e := Force.addContext Γ B
  have bval : Pf (B::Γ) R (2^237+140000) :=
    constantHit (book.map e) reg add v (extra _ tag) (extra _ zero) (extra _ pr)
      (extra _ nx) (extra _ ny) (extra _ no) (get List.mem_cons_self)
  have size := (signedSize (Prefix.sizeGood.trans (by decide)) U D x b σ y o).trans
    (show 1140 ≤ 2^245 by decide)
  have yes : Pf Γ (B.imp R) (2^237+140000+2) := by
    have s := canHitSize (Prefix.sizeGood.trans (by decide)) (k:=1) (by decide) x y o
    have l := Row.Recognize.numeralSize (i:=truthTag v) (by cases v <;> decide) o
    exact (done bval).imp (by rw [depth];unfold B R;omega)
  cases v with
  | false =>
    have no : Pf (S::Γ) S 0 := get List.mem_cons_self
    have bad := ap (extra S (show Pf Γ (S.imp .bot) (2^235) from status)) no
    have f := explode (P:=(numeralF o 1).imp R) bad
    exact pad (f.imp.and (done (extra (S.imp .bot) yes)).imp size) (by decide)
  | true =>
    have no : Pf ((S.imp .bot)::Γ) (S.imp .bot) 0 := get List.mem_cons_self
    have bad := ap no (extra _ (show Pf Γ S (2^235) from status))
    have f := explode (P:=(numeralF o 0).imp R) bad
    exact pad ((done (extra S yes)).imp.and f.imp size) (by decide)

end Q5Bounds.Frontend.SetProof.Prepared.Comparison.Root.Proof.Scan.Truth
end

