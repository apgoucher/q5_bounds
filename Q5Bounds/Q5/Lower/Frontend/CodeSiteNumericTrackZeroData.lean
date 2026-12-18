import Q5Bounds.Q5.Lower.Frontend.CodeSiteNumericEmitEval
import Q5Bounds.Q5.Lower.Frontend.CodeSiteNumericProjectGuards
import Q5Bounds.Q5.Lower.Frontend.CodeRowLogicPair

/-! # Normalising the two zero literals in a grammar constructor -/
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

variable {τ T h c l r R Y Z E : Fin n}

variable {η : Nat → Fin n}

theorem zeroData (A : Base Γ) (v : Index.Eval Γ η (MatrixEval.zero MatrixEval.E) x) :
    ∃ t u, Pf Γ (numeralF t 2) 0 ∧ Pf Γ (pairF t u x) 0 ∧ Pf Γ (number u) 0 ∧
      Pf Γ (numeralF u 0) (2^226) := by
  change Index.Eval Γ η (.bin .pair (.lit 2) (.bin .pair (.lit 0) (.lit 0))) x at v
  cases v with
  | @pair _ _ t u _ l r _ p =>
    cases l with
    | lit _ _ two =>
      refine ⟨t,u,two.enlarge (by decide) le_rfl,p.enlarge (by decide) le_rfl,
        r.numeric.enlarge (by decide) le_rfl,?_⟩
      cases r with
      | @pair _ _ a b _ s t _ q =>
        cases s with
        | lit _ _ e =>
          cases t with
          | lit _ _ f =>
            have ea : Pf Γ (numeralF a 0) 0 := e.enlarge (by decide) le_rfl
            have eb : Pf Γ (numeralF b 0) 0 := f.enlarge (by decide) le_rfl
            have out : Pf Γ (pairF a b u) 0 := q.enlarge (by decide) le_rfl
            let P := pairF a a a
            let C := A.map (Force.addContext Γ P)
            have r := Policy.sameLit A (by decide) ea eb
            have u := Policy.buildPair (x:=a) (y:=a) (c:=a) C
              (pad (Order.AtRank.refl (k:=K) (by decide) C.eq a) (by decide : 2 ≤ 70000))
              (extra P r) (get List.mem_cons_self) (extra P out)
            have eq := u.inlineProof (Policy.zeroNode A ea)
            exact Row.Rejection.Probe.Calc.moveNumeral A 0 (by decide)
              (pad ea (by decide)) (pad eq (by decide))

end Q5Bounds.Frontend.SetProof.Prepared.Comparison.Root.Proof.Scan.Truth
end
