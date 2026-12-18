import Q5Bounds.Q5.Lower.Frontend.CodeSiteNumericEmitVariables
import Q5Bounds.Q5.Lower.Frontend.CodeSiteNumericVariableStack
import Q5Bounds.Q5.Lower.Frontend.CodeSiteTagAtom
import Q5Bounds.Q5.Lower.Frontend.CodeSiteTagQuant

/-! # Reading the formula emitted for zero -/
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

open Q5Bounds.Choice.SetForcing.Certificate (tripleF)
open Source.Forcing.Arithmetic.Test (tagged)
open GuardRewrite (Bi)
open Row.MP.Tag (mapPair mapTag mapLit)
open Row.Rejection.Term (tripleMap)
open Least (someIn)
variable {τ T h c l r R Y Z E : Fin n}
variable {ta body ti j₀ mem bot i₀ k₀ z₀ z' j₁ bt bv : Fin n}

theorem readZero (B : Tag.Supplied Γ G s Λ) (add : adjoinF ∈ Λ)
    (live : Pf Γ (.mem τ (s 2)) 0) (nz : Pf Γ (number z) 0) (np : Pf Γ (number p) 0)
    (fields : Index.Emit.ZeroFields Γ z p ta body ti j₀ mem bot i₀ k₀ z₀ z' j₁ bt bv)
    (v : Pf Γ (variableValue (s 2) (s 4) τ z y) 0) :
    Bi Γ (sat (s 2) (s 3) p τ) (.all (.imp (.mem 0 (s 2).succ) (.imp (.mem 0 y.succ) .bot)))
      K (2^236) := by
  refine (Tag.atAll (d:=2^235+200) (p:=.imp (.mem 0 y.succ) .bot)
    B live np fields.nta fields.nbody fields.allTag fields.allPair (of_decide_eq_true rfl) ?_).pad (by decide)
  intro Δ e arg ord live'
  let C := B.map e
  let F := fields.map e
  have va := carry e v
  rw [valueMap] at va
  have left := newestValue C add (carry e live) arg ord live' F.zero F.left
  have right := shiftedValue C add (carry e live) arg ord live' (Row.MP.numMap e nz)
    F.one F.sum F.right va
  have test := Tag.atom C live' (.inl rfl) F.atom (pad F.left (by decide)) (pad F.right (by decide))
    left right
  have a := Tag.toBi test (by rw [satDepth]; decide)
    (by rw [Row.Rejection.Probe.Logic.Special.Alignment.relSize]; decide)
  have b := Tag.atFalse C live' F.nbot F.nbt F.nbv F.botTag F.botPair F.botValue
  exact (Tag.atImp C live' F.nbody F.nmem F.nbot F.impTag F.impPair F.parts
    (by rw [Row.Rejection.Probe.Logic.Special.Alignment.relSize]; decide) (of_decide_eq_true rfl)
    a b).pad (by decide)

end Q5Bounds.Frontend.SetProof.Prepared.Comparison.Root.Proof.Scan.Truth
end
