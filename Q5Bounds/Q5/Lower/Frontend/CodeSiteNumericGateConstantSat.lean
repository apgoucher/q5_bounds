import Q5Bounds.Q5.Lower.Frontend.CodeSiteNumericGateConstant
import Q5Bounds.Q5.Lower.Frontend.CodeSiteNumericEmitSelect
import Q5Bounds.Q5.Lower.Frontend.CodeRowGateBinary

/-! # The two constant expressions give the correct sign at every live stack

The false formula is compiled to falsum. Truth uses the implication
with two false operands. Only the first operand has to be refuted.
-/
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
open Row.MP.Witness.Reach.Grow (outputGuard)

private theorem lowStatus (A : Base Γ) (G : Ground Γ U) (live : Pf Γ (.mem σ U) 0)
    (nb : Pf Γ (number b) 0) (tx : Pf Γ (numeralF t 0) 0)
    (ty : Pf Γ (numeralF u 0) 0) (p : Pf Γ (pairF t u b) 0) :
    Pf Γ ((sat U D b σ).imp .bot) (2^233) := by
  have nt : Pf Γ (number t) 512 := by
    rw [numeralF] at tx
    exact (G.env.zero tx.arithmetic).enlarge (by decide) (by decide)
  have nu : Pf Γ (number u) 512 := by
    rw [numeralF] at ty
    exact (G.env.zero ty.arithmetic).enlarge (by decide) (by decide)
  exact Row.Rejection.Gate.constant false A G (pad live (by decide)) (pad nb (by decide))
    nt nu tx p ty

private theorem highStatus (A : Base Γ) (G : Ground Γ U) (live : Pf Γ (.mem σ U) 0)
    (nb : Pf Γ (number b) 0)
    (lab : Pf Γ (numeralF i 7) 0) (outer : Pf Γ (pairF i j b) 0)
    (inner : Pf Γ (pairF p q j) 0) (tx : Pf Γ (numeralF t 0) 0)
    (ty : Pf Γ (numeralF u 0) 0) (left : Pf Γ (pairF t u p) 0)
    (right : Pf Γ (pairF v w q) 0) :
    Pf Γ (sat U D b σ) (2^233+6000) := by
  let ex := Force.comp (Force.addContext Γ (number p)) (Force.addContext _ (number q))
  let Θ := number q :: number p :: Γ
  have l : Pf Θ (number p) 0 := get (.tail _ List.mem_cons_self)
  have r : Pf Θ (number q) 0 := get List.mem_cons_self
  have e := (G.map ex)
  have k : Pf Θ (.mem σ U) 0 := carry ex live
  have f := lowStatus (D:=D) (A.map ex) e k l (Row.MP.Tag.mapLit ex tx)
    (Row.MP.Tag.mapLit ex ty) (Row.MP.Tag.mapPair ex left)
  let P := sat U D p σ
  let Q := sat U D q σ
  let R := sat U D b σ
  have contra : Pf (P::Θ) .bot (2^233+1) :=
    ap (extra P f) (get (d:=0) List.mem_cons_self)
  have imp : Pf Θ (P.imp Q) (2^233+100) := by
    apply (extra (Q.imp .bot) contra).impI.classical.impI.enlarge _ (by decide)
    simp only [price,K,P,Q,depth,satDepth];decide
  have h : Pf Θ (law R (P.imp Q)) (2^233) :=
    Row.Rejection.Gate.binary (D:=D) 7 (by decide) (A.map ex) e (pad k (by decide))
      (pad (carry ex nb) (by decide)) (pad l (by decide)) (pad r (by decide))
      (Row.MP.Tag.mapLit ex lab) (Row.MP.Tag.mapPair ex outer) (Row.MP.Tag.mapPair ex inner)
  have t := ap (h.right (by
    simp only [price,K,P,Q,R,depth_and,depth,satDepth];decide)) imp
  have np := (outputGuard left.arithmetic).enlarge (show AddSeed.K ≤ K by decide) le_rfl
  have nq := (outputGuard right.arithmetic).enlarge (show AddSeed.K ≤ K by decide) le_rfl
  exact pad ((t.inlineProof (extra (number p) nq)).inlineProof np) (by decide)

theorem constantStatus (A : Base Γ) (G : Ground Γ U)
    (h : Least.Fixed Γ Index.Emit.operator N U U U H) (v : Bool)
    (tag : Pf Γ (numeralF t (truthTag v)) 0) (pr : Pf Γ (pairF t w x) 0)
    (row : Pf Γ (entryF 1 H z x b) 0) (live : Pf Γ (.mem σ U) 0)
    (nb : Pf Γ (number b) 0) :
    Pf Γ (Row.Propositional.signed v (sat U D b σ)) (2^235) := by
  let P := sat U D b σ
  cases v with
  | false =>
    let e := Force.addContext Γ P
    have q : Pf (P::Γ) .bot (2^234) := by
      refine pad (Index.Emit.bottom (d:=2^233+1) (A.map e) (h.map e)
        (extra P tag) (extra P pr) (extra P row) ?_) (by decide)
      intro m Δ f j i k l r p
      have i := Force.comp e j
      have sat := carry j (get (Γ:=P::Γ) (p:=P) (d:=0) List.mem_cons_self)
      unfold P at sat
      rw [satMap] at sat
      exact ap (lowStatus (A.map i) (G.map i) (carry i live) (carry i nb) l r p) sat
    exact q.impI.enlarge (max_le le_rfl (by simp only [P,K,price,depth,satDepth];decide))
      (by decide)
  | true =>
    let R := P.imp .bot
    let e := Force.addContext Γ R
    have q : Pf (R::Γ) .bot (2^234) := by
      refine pad (Index.Emit.top (d:=2^233+6001) (A.map e) (h.map e)
        (extra R tag) (extra R pr) (extra R row) ?_) (by decide)
      intro m Δ f j _ _ _ _ _ _ _ _ lab outer inner tx ty left _ _ right
      have i := Force.comp e j
      have no := carry j (get (Γ:=R::Γ) (p:=R) (d:=0) List.mem_cons_self)
      unfold R P at no
      rw [rename,satMap] at no
      exact ap no (highStatus (A.map i) (G.map i) (carry i live) (carry i nb)
        lab outer inner tx ty left right)
    apply q.impI.classical.enlarge _ (by decide)
    simp only [R,P,K,price,depth,satDepth];decide

theorem constant (book : Tag.Supplied Γ G s Λ) (reg : Registered Λ)
    (add : adjoinF ∈ Λ) (h : Least.Fixed Γ Index.Emit.operator N (s 2) (s 2) (s 2) H)
    (v : Bool) (tag : Pf Γ (numeralF t (truthTag v)) 0) (zero : Pf Γ (numeralF w 0) 0)
    (pr : Pf Γ (pairF t w x) 0) (row : Pf Γ (entryF 1 H z x b) 0)
    (live : Pf Γ (.mem σ (s 2)) 0) (nx : Pf Γ (number x) 0) (nb : Pf Γ (number b) 0)
    (ny : Pf Γ (number y) 0) (no : Pf Γ (number o) 0) :
    Pf Γ (signed (combined Rest.rest) (s 2) (s 3) x b σ y o) (2^238) :=
  constantValue book reg add v tag zero pr nx ny no
    (constantStatus book.basis book.ground h v tag pr row live nb)

end Q5Bounds.Frontend.SetProof.Prepared.Comparison.Root.Proof.Scan.Truth
end

