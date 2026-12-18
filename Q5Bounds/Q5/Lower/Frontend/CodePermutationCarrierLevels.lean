import Q5Bounds.Q5.Lower.Frontend.CodePermutationCarrierSupport
import Q5Bounds.Q5.Lower.Frontend.CodePermutationMemberRank
import Q5Bounds.Q5.Lower.Frontend.CodeTotalBoth
import Q5Bounds.Q5.Lower.Frontend.ForcingJointReverse

/-! # Rank transport at an arbitrary ordinal

For a level strictly below the high stage, apply the registered lower-level
totality proof and identify its image by functionality. Otherwise use the
upper endpoint report and monotonicity. The input at the requested level
supplies its level witness, including when it lies above the stage.
-/
noncomputable section
namespace Q5Bounds.Frontend.SetProof.Greatest.Permutation.Carrier
open Q5Bounds.Q5.Lower
open LaverWA0 VonNeumannArithmetic
open CodeInduction
open Force (Pf K get pad ap carry comp)
open SetArithmetic (rename two three)
open GraphKit (depth depth_and depth_ex depth_rename)
open GraphKit.Orders (inLevelF dep_in relationF dep_relation stepF coordinateF)
open Q5Bounds.Frontend.SetProof.Order (EqEnv extra)
open Order.Compose (Hit Goal done raw renRaw depthRaw)
open Q5Bounds.Choice.SetForcing.Term (consistentF rowF)
open Decide
open private Line.rename_and Line.rename_comp Line.rename_ex
  from Q5Bounds.Q5.Lower.Frontend.CodeLineTheory
variable {n m d e : Nat} {Γ : List (HF.Formula n)} {Δ : List (HF.Formula m)}
    {f : Fin n → Fin m} {b C D F G M S g x x' y y' : Fin n}

open Order.Compose (renIn ordOfReg inOfMem)
open Q5Bounds.Theory (ordinalFormula)
open private NameChild.existsLevel from Q5Bounds.Q5.Lower.Frontend.CodeNameChildLevel
variable {t p q w v ν : Fin n}

structure Data (Γ : List (HF.Formula n)) (b M F S : Fin n) : Prop where
  high : CheckRank.Frame Γ b M
  ord : Order.Compose.Joint.Ordinals.Inputs Γ
  ext : Ext Γ
  pairs : Order.pairLaw n ∈ Γ
  sw : Swaps Γ S
  desc : Pf Γ (graph .condition F M S) 0
  fn : Pf Γ (functional F) 0
  rev : Pf Γ (Reverse.symmetric F) 0
  levels : Pf Γ (Total.allLevels F b) 0

theorem Data.map (a : Data Γ b M F S) (i : Force.extend f Γ Δ) :
    Data Δ (f b) (f M) (f F) (f S) := by
  have u := carry i a.levels
  rw [Total.renAll] at u
  exact ⟨a.high.map i,a.ord.map i,a.ext.map i,Graph.carryPair i a.pairs,a.sw.map i,
    carryGraph i a.desc,carry i a.fn,carry i a.rev,u⟩

private theorem levelEq (E : EqEnv Γ) (e : Pf Γ (.eq t b) 0)
    (hi : Pf Γ (inLevelF y b) (2^130)) : Pf Γ (inLevelF y t) (2^130+12200) := by
  have j : Pf Γ (rename (Fin.cases b (fun _ : Fin 1 => y)) (inLevelF 1 0)) (2^130) := by
    rw [renIn]
    exact hi
  have u := changeFirst E (inLevelF (1 : Fin 2) 0) ((dep_in ..).trans (by decide))
    (fun _ => y) (E.symm e) j
  rw [renIn] at u
  exact u

theorem Data.byLevel (a : Data Γ b M F S) (o : Pf Γ (ordinalFormula t) 512)
    (src : Pf Γ (inLevelF x t) 96) (hi : Pf Γ (inLevelF y b) (2^130))
    (lo : Pf (.mem t b :: Γ) (inLevelF y t) (2^241)) :
    Pf Γ (inLevelF y t) (2^241+20) := by
  let C := orF (.mem b t) (.eq t b)
  have l : Hit Γ (orF (.mem t b) C) (2^110+54) :=
    ⟨a.ord.compare o (pad (ordOfReg a.high.reg) (by decide)),of_decide_eq_true rfl⟩
  have r : Hit (C :: Γ) (orF (.mem b t) (.eq t b)) 0 :=
    ⟨get List.mem_cons_self,of_decide_eq_true rfl⟩
  have sm := (dep_in y t).trans (show 60 ≤ 430 by decide)
  let Z := HF.Formula.mem b t
  let U := HF.Formula.eq t b
  have v := Order.Compose.mono ((a.high.ground.push C).push Z)
    (extra Z (extra C o)) (NameChild.existsLevel (extra Z (extra C src)))
    (get (u:=Z) (d:=0) List.mem_cons_self) (extra Z (extra C hi))
  have z := levelEq ((a.sw.eq.push C).push U) (t:=t) (get List.mem_cons_self)
    (extra U (extra C hi))
  exact Graph.casesOr l sm lo (Graph.casesOr r sm v z)

theorem Data.endpoints (a : Data Γ b M F S) (e : Pf Γ (entry F x y) 0) :
    Pf Γ (inLevelF x b) 14000 ∧ Pf Γ (inLevelF y b) 14000 := by
  have v := Hit.mk (readEntry a.sw.eq a.desc (pad e (by decide)))
    ((reportSmall ..).trans (by decide))
  exact ⟨pad (inOfMem a.high.lev v.left.pf) (by decide),
    pad (inOfMem a.high.lev v.right.left.pf) (by decide)⟩

private theorem Data.low (a : Data Γ b M F S) (e : Pf Γ (entry F x y) 0)
    (tb : Pf Γ (.mem t b) 24) (src : Pf Γ (inLevelF x t) 96) :
    Pf Γ (inLevelF y t) (2^241) := by
  have r := Total.useAll a.levels (selfExtension Γ) t x (pad tb (by decide)) (pad src (by decide))
  have u := Hit.mk r ((Total.valueSize ..).trans (by decide))
  let P := andF (inLevelF 0 t.succ) (entry F.succ x.succ 0)
  have i := Order.added P Γ
  have fresh : Pf (P :: Γ.map (rename Fin.succ)) (uniqueAt F.succ x.succ) 2 :=
    ((carry i a.fn).allE x.succ).enlarge (of_decide_eq_true rfl) le_rfl
  have eq := uniqueUse (y:=0) (z:=y.succ) fresh u.opened.right.pf
    (pad (carry i e) (by decide))
  refine pad (u.elim (p:=inLevelF y t) (e:=6004) ?_ ((dep_in ..).trans (by decide))) (by decide)
  rw [renIn]
  let A := HF.Formula.eq y.succ 0
  have f := a.sw.eq.map i
  exact done (cite (f.symm eq) (of_decide_eq_true rfl) ((dep_in ..).trans (by decide))
    (CheckRank.move f (x:=y.succ) u.opened.left.pf))

theorem Data.keeps (a : Data Γ b M F S) : KeepsLevel Γ F := by
  intro m Δ f i x y t e c src
  have k := a.map i
  have o : Pf Δ (ordinalFormula t) 512 := by
    let P := coordinateF t
    have r : Pf (P :: Δ) P 0 := get List.mem_cons_self
    exact pad (cite c ((GraphKit.Orders.dep_coord ..).trans (by decide))
      (of_decide_eq_true rfl) (ordOfReg (Order.Compose.regularAt r))) (by decide)
  refine pad (k.byLevel o src (pad (k.endpoints e).2 (by decide)) ?_) (by decide)
  exact (k.map (plusHyp Δ (.mem t (f b)))).low (extra _ e)
    (get List.mem_cons_self) (extra _ src)

end Q5Bounds.Frontend.SetProof.Greatest.Permutation.Carrier
end
