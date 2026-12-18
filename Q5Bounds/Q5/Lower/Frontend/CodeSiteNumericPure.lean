import Q5Bounds.Q5.Lower.Frontend.CodeSiteNumericPureAll

/-! # Reading the emitted program for any open pure set formula -/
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

open Q5Bounds.Choice.SetForcing.Certificate (tripleF)
open Source.Forcing.Arithmetic.Test (tagged)
open GuardRewrite (Bi)
open Row.MP.Tag (mapPair mapTag mapLit)
open Row.Rejection.Term (tripleMap)
open Least (someIn)
variable {τ T h c l r R Y Z : Fin n}

open MatrixEval (E)
open Index.Emit (Value)
open Q5Bounds.Choice.Relativize (rel)
open private MatrixEval.RejectRoot.Numeric.Emit.pure
  MatrixEval.RejectRoot.Numeric.Emit.shift
  from Q5Bounds.Q5.Lower.RootMatch
variable {η : Nat → Fin n} {ρ : Fin k → E} {μ : Fin k → Fin n}
  {α β : E} {e : Nat}

private theorem pureAt (q : HF.Formula k)
    (B : Tag.Supplied Γ G s Λ) (add : adjoinF ∈ Λ)
    (live : Pf Γ (.mem τ (s 2)) 0)
    (a : Aligned Γ (s 2) (s 4) τ η ρ μ d) (lo : 2^234 ≤ d) :
    Meaning Γ (s 2) (s 3) τ η (MatrixEval.RejectRoot.Numeric.Emit.pure ρ q)
      (rel q (s 2) μ) (max (2^235) d+1102000 + depth (rel q (s 2) μ)*50000) := by
  induction q generalizing n d with
  | bot =>
    exact (Meaning.bottom B.basis B.ground live).raise (by omega)
  | eq i j => exact (Aligned.eq a B live i j).raise (by omega)
  | mem i j => exact (Aligned.mem a B live i j).raise (by omega)
  | imp p q l r =>
    have left := l B live a lo
    have right := r B live a lo
    rw [MatrixEval.RejectRoot.Numeric.Emit.pure,rel]
    exact (Meaning.arrow B.basis B.ground live left right).raise (by rw [depth];omega)
  | all p h =>
    let t := depth (rel p (s 2).succ (Fin.cases 0 (Fin.succ ∘ μ)))
    refine (pureAll (η:=η) (d:=max (2^235) (d+20000)+1102000+t*50000)
      B live p ρ μ ?_).raise ?_
    · intro m Δ f e x σ arg ord fresh
      have u := h (B.map e) fresh
        (Aligned.pushAt (a.map e) (B.map e) add (carry e live) arg ord fresh lo)
        (by omega)
      rw [Tag.depthRel p _ _ (s 2).succ (Fin.cases 0 (Fin.succ ∘ μ))] at u
      exact u
    · unfold t
      rw [rel,depth,depth]
      omega

theorem readPure (B : Tag.Supplied Γ G s Λ) (add : adjoinF ∈ Λ)
    (live : Pf Γ (.mem τ (s 2)) 0) (q : HF.Formula k)
    (a : Aligned Γ (s 2) (s 4) τ η ρ μ (2^234+40000)) :
    Meaning Γ (s 2) (s 3) τ η (MatrixEval.RejectRoot.Numeric.Emit.pure ρ q)
      (rel q (s 2) μ) (2^236) := by
  constructor
  intro m Δ f e b v h
  exact ((pureAt q B add live a (by decide)).read e v h).pad (by omega)

end Q5Bounds.Frontend.SetProof.Prepared.Comparison.Root.Proof.Scan.Truth
end
