import Q5Bounds.Q5.Lower.Frontend.CodeSiteNumericGateConstant
import Q5Bounds.Q5.Lower.Frontend.CodeSiteNumericTrackOutput

/-! # The zero compiler can answer on every numerical stack -/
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
variable {τ T h c l r R Y Z E : Fin n}

open private zeroBody from Q5Bounds.Q5.Lower.Frontend.CodeSitePositiveProofZero

theorem zeroHit (book : Tag.Supplied Γ G s Λ) (reg : Registered Λ)
    (add : adjoinF ∈ Λ) (two : Pf Γ (numeralF t 2) 0)
    (zero : Pf Γ (numeralF u 0) 0) (pr : Pf Γ (pairF t u x) 0)
    (nx : Pf Γ (number x) 0) (ny : Pf Γ (number y) 0) (nu : Pf Γ (number u) 0) :
    Pf Γ (CanHit (combined Rest.rest) 0 x y u) (40024+2^237) := by
  let ρ : Fin 6 → Fin n := Fin.cases u (Fin.cases y (Fin.cases x (three t u u)))
  have input : Policy.Input .zero Γ ρ := by
    change Policy.assumptions Γ ρ 3 zeroBody
    simp only [zeroBody, Policy.assumptions, Line.rename_num, Line.rename_pair]
    exact ⟨zero,two,pr,trivial⟩
  have out : Pf Γ (rename ρ Policy.zero.result) 2 :=
    Order.AtRank.refl (by decide) book.basis.eq u
  have ew : Pf Γ (empty u) 0 := by rw [numeralF] at zero;exact zero
  have fw := pad (finiteEmpty (pad nu (by decide))) (show 600 ≤ 40024 by decide)
  exact input.hit book reg.union add (W:=u) rfl nx.arithmetic ny.arithmetic nu.arithmetic
    fw (acceptEmpty (pad ew (by decide))) out

theorem zeroTotal (book : Tag.Supplied Γ G s Λ) (reg : Registered Λ)
    (add : adjoinF ∈ Λ) (two : Pf Γ (numeralF t 2) 0)
    (zero : Pf Γ (numeralF u 0) 0) (pr : Pf Γ (pairF t u x) 0)
    (nx : Pf Γ (number x) 0) (nu : Pf Γ (number u) 0) :
    Pf Γ (total (combined Rest.rest) (s 2) (s 4) σ N w x u) (2^237+41000) := by
  let L := HF.Formula.mem 0 (s 2).succ
  let Z := number (0 : Fin (n+1))
  let A := Assigned (combined Rest.rest) (s 4).succ σ.succ N.succ w.succ 0
  let Δ := L :: Γ.map (rename Fin.succ)
  have e := Force.comp (Strong.bind Γ L)
    (Force.comp (Force.addContext Δ Z) (Force.addContext (Z::Δ) A))
  have h := zeroHit (y:=0) (book.map e) reg add (mapLit e two) (mapLit e zero)
    (mapPair e pr) (Row.MP.numMap e nx) (get (.tail _ List.mem_cons_self)) (Row.MP.numMap e nu)
  exact pad ((done h).imp.imp.imp.all
    ((totalSize (Prefix.sizeGood.trans (by decide)) (s 2) (s 4) σ N w x u).trans (by decide)))
    (by decide)

end Q5Bounds.Frontend.SetProof.Prepared.Comparison.Root.Proof.Scan.Truth
end
