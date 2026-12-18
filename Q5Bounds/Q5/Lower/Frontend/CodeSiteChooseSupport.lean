import Q5Bounds.Q5.Lower.Frontend.CodeSiteChooseSupportRanks
import Q5Bounds.Q5.Lower.Frontend.CodeSiteChooseSupportIndices
import Q5Bounds.Q5.Lower.Frontend.CodeSiteChooseRank
import Q5Bounds.Q5.Lower.Frontend.CodeSiteChooseEmpty

/-! # Combining the three raw support clauses for a mixed condition -/
noncomputable section
namespace Q5Bounds.Frontend.SetProof.Prepared.Bearing.HeadSite.Five.Mixing
open Q5Bounds.Q5.Lower
open LaverWA0 VonNeumannArithmetic
open CodeInduction CodeInduction.ForcedFinish
open SetArithmetic (rename two three)
open GraphKit
open Force (Pf get carry pad ap)
open private Line.rename_comp Line.rename_and Line.rename_ex Line.rename_number
  from Q5Bounds.Q5.Lower.Frontend.CodeLineTheory
open Q5Bounds.Frontend.SetProof.Order
open Order.Compose
open Q5Bounds.Theory (ordinalFormula)
variable {n m d : Nat} {Γ : List (HF.Formula n)} {Δ : List (HF.Formula m)}
  {Ω : List (HF.Formula 1)} {f : Fin 19 → Fin n} {b x c L N : Fin n}

open Q5Bounds.Choice.SetForcing.Term (rowF hasF unionF)
open Q5Bounds.Choice.SetForcing.Certificate (tripleF)
open GraphKit.Orders (stepF dep_fire inLevelF cutF dep_cut)
open Q5Bounds.Frontend.SetProof.Decide
variable {M V H B D η e w τ i p y a δ T g t ρ U C : Fin n} {Q : HF.Formula n}

open GraphKit.Orders (coordinateF dep_coord dep_in)
open GraphKit.Orders (regularF)
variable {s r : Fin n}

theorem mixedRaw (k : SupportData Γ B D s η δ)
    (h : Pf Γ (spec M V H B D η e) 0)
    (old : Hit Γ (raw H) 72) (c : Common Γ B D η e) :
    Pf Γ (raw M) (2^241) := by
  let r := added (regularF 0) Γ
  let i := added (coordinateF 0) Γ
  have a := carry r h
  have b := carry i h
  rw [specMap] at a b
  have l := mixedRanks (θ:=0) (k.map r) (get List.mem_cons_self)
    old.fields.right.left.fresh.start a (c.map r)
  have u := mixedIndices (θ:=0) (k.laws.ground.equality.map i) (get List.mem_cons_self)
    old.fields.right.right.fresh.start b (c.map i)
  have z := (rowsTyped k h old).leftRight (l.imp.all.leftRight u.imp.all)
  have sz := Order.Compose.small (depthRaw M)
  rw [rawEq] at sz ⊢
  exact pad (z sz) (by decide)

end Q5Bounds.Frontend.SetProof.Prepared.Bearing.HeadSite.Five.Mixing
end
