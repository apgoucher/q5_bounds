import Q5Bounds.Q5.Lower.Frontend.CodeSiteNumericVariableUnique

/-! # Moving a variable lookup between the two assignments

The source and destination positions from the tracking relation are
uniquely determined by the two sums. The common value is uniquely
determined by the lookup on the original assignment alone.
-/
noncomputable section
namespace Q5Bounds.Frontend.SetProof.Prepared.Comparison.Root.Proof.Scan.Truth
open Q5Bounds.Q5.Lower
open Q5Bounds.Choice.SetForcing.Certificate (tripleF)
open LaverWA0 VonNeumannArithmetic CodeInduction
open Source.Forcing.Arithmetic.Test (tagged)
open Source.Forcing.Decoder (four)
open SetArithmetic (rename two three)
open GraphKit (depth depth_ex depth_and depth_rename)
open HistoryAgreement.Graph (Ground)
open Row.Rejection.Term (tripleMap)
open Row.MP.Witness.Reach (Base)
open Row.Rejection.Trail (Fits done)
open Strong (Pf K carry pad get ap extra room fit)
open Least (someIn)
open private Line.rename_number Line.rename_comp Line.rename_num Line.rename_pair Line.rename_plus
  Line.rename_and Line.rename_ex from Q5Bounds.Q5.Lower.Frontend.CodeLineTheory
open private Row.MP.parts from Q5Bounds.Q5.Lower.Frontend.CodeRowMPInversion
variable {n m d e : Nat} {Γ : List (HF.Formula n)} {Δ : List (HF.Formula m)}
  {f : Fin n → Fin m} {U T D H σ τ x y i j k z a N h p b w r u v : Fin n}
  {good : HF.Formula 1} {Q : HF.Formula n}

open Row.Rejection.Probe.Logic.Special.Counter
open private Row.Rejection.Probe.Logic.Special.Counter.identify
  Row.Rejection.Probe.Logic.Special.Counter.shiftSum
  from Q5Bounds.Q5.Lower.Frontend.CodeRowTableReadGuard

theorem trackAtSize (U T σ τ i w r j k v : Fin n) :
    depth (trackAt U T σ τ i w r j k v) ≤ 200 := by
  have h (x y z : Fin n) : depth (plus x y z) = 77 := AddAdvance.graphDepth x y z
  simp only [trackAt,depth_and,AddAdvance.numDepth,h,valueSize]
  decide

theorem addTwice (A : Base Γ) (s₁ : Pf Γ (plus i w j) 24)
    (s₂ : Pf Γ (plus j r k) 24) (q₁ : Pf Γ (plus i w x) 3200)
    (q₂ : Pf Γ (plus x r y) 3200) : Pf Γ (.eq y k) (2^221) := by
  have h := Row.Rejection.Probe.Logic.Special.Counter.identify A q₁ s₁
  let P := plus x r y
  have f := Force.addContext Γ P
  have a (z : Fin n) := Order.AtRank.refl (k:=K) (by decide) (A.map f).eq z
  have b := Row.Rejection.Probe.Logic.Special.Counter.shiftSum (A.map f) (x:=x) (y:=r) (z:=y)
    (get List.mem_cons_self) (extra P h) (a r) (a y)
  exact pad (Row.Rejection.Probe.Logic.Special.Counter.identify A (b.inlineProof q₂) s₂) (by decide)

theorem valueCongr (A : Base Γ) (k' : Pf Γ (.eq y k) (2^221))
    (v' : Pf Γ (.eq v u) (2^231+530000))
    (a : Pf Γ (variableValue U T τ y v) 3200) :
    Pf Γ (variableValue U T τ k u) (2^231+540000) := by
  let l : Fin 5 → Fin n := Fin.cases U (four T τ y v)
  let r : Fin 5 → Fin n := Fin.cases U (four T τ k u)
  have b (z : Fin n) := Order.AtRank.refl (k:=K) (by decide) A.eq z
  have z : Order.AtRank.Agree K Γ l r (2^231+530010) := by
    refine Fin.cases ?_ (Fin.cases ?_ (Fin.cases ?_ (Fin.cases ?_ (Fin.cases ?_ fun i => i.elim0))))
    · exact ⟨pad (b U) (by decide),pad (b U) (by decide)⟩
    · exact ⟨pad (b T) (by decide),pad (b T) (by decide)⟩
    · exact ⟨pad (b τ) (by decide),pad (b τ) (by decide)⟩
    · exact ⟨pad k' (by decide),pad (Order.AtRank.symm (by decide) A.eq k') (by decide)⟩
    · exact ⟨pad v' (by decide),pad (Order.AtRank.symm (by decide) A.eq v') (by decide)⟩
  have h := Order.AtRank.congr A.eq (variableValue 0 1 2 3 4)
    (by rw [valueSize]; decide) _ _ z (by decide)
  rw [valueMap,valueMap,valueSize] at h
  exact pad (ap h a) (by decide)

theorem transferAt (C : Env Γ U T σ) (s₁ : Pf Γ (plus i w j) 24)
    (s₂ : Pf Γ (plus j r k) 24) (a : Pf Γ (variableValue U T σ i u) 3200)
    (s : Pf Γ (trackAt U T σ τ i w r x y v) 24) :
    Pf Γ (variableValue U T τ k u) (2^231+540000) := by
  obtain ⟨_,h,_,z⟩ := Row.MP.parts s ((trackAtSize ..).trans (by decide))
  obtain ⟨_,h,_,z⟩ := Row.MP.parts h z
  obtain ⟨q₁,h,_,z⟩ := Row.MP.parts h z
  obtain ⟨q₂,h,_,z⟩ := Row.MP.parts h z
  obtain ⟨v₁,v₂,_⟩ := Row.MP.parts h z
  have e := addTwice C.base s₁ s₂ (pad q₁ (by decide)) (pad q₂ (by decide))
  exact valueCongr C.base e (uniqueValue C (pad v₁ (by decide)) a) (pad v₂ (by decide))

end Q5Bounds.Frontend.SetProof.Prepared.Comparison.Root.Proof.Scan.Truth
end
