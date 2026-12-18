import Q5Bounds.Q5.Lower.Frontend.CodeSiteChooseOrigin
import Q5Bounds.Q5.Lower.Frontend.CodeSiteChooseTrigger
import Q5Bounds.Q5.Lower.Frontend.ForcingJointSub
import Q5Bounds.Q5.Lower.Frontend.CodeJointLiveFilter

/-! If an extension fires a mixed row, it extends each half of the guard.
Both are subsets of the guard and inherit its rank bound. -/
noncomputable section
namespace Q5Bounds.Frontend.SetProof.Prepared.Bearing.HeadSite.Five.Mixing
open Q5Bounds.Q5.Lower
open LaverWA0 VonNeumannArithmetic
open CodeInduction CodeInduction.ForcedFinish
open SetArithmetic (rename two three)
open GraphKit
open Force
open private Line.rename_comp Line.rename_and Line.rename_ex Line.rename_number
  from Q5Bounds.Q5.Lower.Frontend.CodeLineTheory
open Q5Bounds.Frontend.SetProof.Order
open Order.Compose
open Q5Bounds.Theory (ordinalFormula)
variable {n m d : Nat} {Γ : List (HF.Formula n)} {Δ : List (HF.Formula m)}
  {Ω : List (HF.Formula 1)} {f : Fin 19 → Fin n} {b x c L N : Fin n}

open Q5Bounds.Choice.SetForcing.Term (rowF hasF unionF)
open GraphKit.Orders (regularF cutF inLevelF dep_in dep_cut)
variable {M V H B D η e w τ i p y a : Fin n}
open GraphKit.Orders (relationF stepF dep_relation dep_step dep_triple)
open Decide PinBuild
open GroundRules (Rule Ready)
open private renameId from Q5Bounds.Q5.Lower.Frontend.CodeSetBlock
variable {s t X Y U v k g : Fin n} {Q : HF.Formula n}

open Q5Bounds.Choice.SetForcing.Certificate (tripleF)
open Q5Bounds.Choice.SetForcing.Term (consistentF)
open private Q5Bounds.Choice.SetForcing.Term.fireF from Q5Bounds.Choice.TermTest
local notation "fires" => Q5Bounds.Choice.SetForcing.Term.fireF
open GraphKit.Orders (dep_fire dep_con coordinateF)
open Greatest.Permutation (Row openRow)
variable {δ r z τ' i' x' b' j k' l h : Fin n}

open private Decide.NameChild.existsLevel from Q5Bounds.Q5.Lower.Frontend.CodeNameChildLevel

theorem subGuard (u : Pf Γ (unionF a p b) 0) : Pf Γ (sub a b) 57 ∧ Pf Γ (sub p b) 57 := by
  have z := (Hit.mk u (of_decide_eq_true rfl)).fresh.right
  let L := HF.Formula.mem 0 a.succ
  let R := HF.Formula.mem 0 p.succ
  have sm : depth (orF L R) ≤ 430 := of_decide_eq_true rfl
  have v := (z.under L).ap
    (Greatest.Permutation.Switch.left (get (d:=0) List.mem_cons_self) sm)
  have w := (z.under R).ap
    (Greatest.Permutation.Switch.right (get (d:=0) List.mem_cons_self) sm)
  exact ⟨pad ((done v.pf).imp.all (of_decide_eq_true rfl)) (by decide),
    pad ((done w.pf).imp.all (of_decide_eq_true rfl)) (by decide)⟩

private theorem guardRank (k : Ground Γ) (o : Pf Γ (ordinalFormula τ) 640)
    (ib : Pf Γ (inLevelF b τ) 112) (inc : Pf Γ (sub p b) 57) :
    Pf Γ (inLevelF p τ) (2^120) := by
  have h := lowerOfIn (k.uniformAt o) ib
  let P := andF (.mem 0 τ.succ) (bounded b.succ 0)
  have j := Hit.mk h (Order.Compose.small (lowerDepth ..))
  have subp : Pf (P :: Γ.map (rename Fin.succ)) (sub p.succ b.succ) 57 :=
    carry (added P Γ) inc
  have l := Search.Reflection.Operation.Forward.Joint.Live.subBound j.opened.right.pf subp
  have r : Pf Γ (lowerBound p τ) (2^110) := by
    apply pad (d:=max (max (max (2^100+2) 640+1) 112+128) 103+48) _ (by decide)
    refine j.elim (e:=103) ?_ (Order.Compose.small (lowerDepth ..))
    rw [renLower]
    exact done (lowerOfBound j.opened.left.pf l)
  exact pad (fromLower k o (Decide.NameChild.existsLevel ib) r) (by decide)

theorem Stage.splitGuard (z : Stage Γ g δ V) (lt : Pf Γ (.mem τ δ) 0)
    (h : Pf Γ (tripleF g τ t b) 24) (u : Pf Γ (unionF a p b) 0) :
    Pf Γ (stepF g τ t a) (2^120+86) ∧ Pf Γ (stepF g τ t p) (2^120+86) := by
  have o := ordinalDown (PinBuild.ordinal (t:=δ) (pad z.regular (by decide))) lt
  have q : Pf Γ (stepF g τ t b) 64 := pad ((Joint.historyRow z.history lt t b).left.ap h).pf
    (by decide)
  have v := (unpack q).right.left.pf
  obtain ⟨l,r⟩ := subGuard u
  exact ⟨Joint.shrink q (pad l (by decide)) (guardRank z.ground o v l),
    Joint.shrink q (pad r (by decide)) (guardRank z.ground o v r)⟩

end Q5Bounds.Frontend.SetProof.Prepared.Bearing.HeadSite.Five.Mixing
end
