import Q5Bounds.Q5.Lower.Frontend.CodeSiteRankPowerFilter

/-! # Every live covered name in the stage contributes its empty tags

Both the stage and the power name are fixed. A candidate may arrive
after arbitrary further extensions of the ground context. -/
noncomputable section
namespace Q5Bounds.Frontend.SetProof.Search.Reflection.Operation.Forward.Joint.Lookup.Listing
open Q5Bounds.Q5.Lower
open LaverWA0 VonNeumannArithmetic
open CodeInduction
open SetArithmetic (rename two)
open GraphKit (depth depth_and depth_ex depth_rename)
open Order.Compose (Hit Goal done level)
open Force (Pf K T Site named get ap pad carry comp)
open Decide
open CodeInduction.ForcedFinish
open private Line.rename_and Line.rename_ex Line.rename_comp
  from Q5Bounds.Q5.Lower.Frontend.CodeLineTheory
variable {n m d h : Nat} {Γ : List (HF.Formula n)} {Δ : List (HF.Formula m)}
  {w : Site n} {f : Fin n → Fin m} {Ω : List (HF.Formula 1)}
  {W κ L b M U x y c p : Fin n} {q : HF.Formula n}
open Measure.Pinned (targetSite)
open Prepared.Bearing.HeadSite (expanded)
open Atoms.EqLogic (activeDepth)
variable {α : Fin 19 → Fin n} {s r t z u v a j : Fin n}

open Force (tr valid edge carryValid carryEdge carryTr N)
open Atoms.EqLogic (eqAt memAt active carryEq)
open Foundation (carryMem)
namespace Power
variable {b : Fin n}

open SetArithmetic (three)
open Order.Compose (sub iffF)
open private Family.readTag from Q5Bounds.Q5.Lower.Frontend.CodeFamilyCleanTag
variable {J : Fin n}
local notation "op" => VonNeumannArithmetic.ordered

variable {θ : Fin n}
open private Graph.activate from Q5Bounds.Q5.Lower.Frontend.CodeCheckRealise

theorem Filtered.put (h : Filtered Γ w u J z)
    (l : Pf Γ (.mem r J) d) (tag : Pf Γ (Graph.tag b r) d) (live : Pf Γ (named w b) d)
    (c : Pf Γ (coverAt w b u) d) : Pf Γ (.mem r z) (d+128) := by
  have p : Goal Γ (test w u r) (d+60) := by
    unfold test
    refine Goal.witness (d:=d+48) b ?_
    simp only [Line.rename_and,Graph.tagMap,coverMap]
    exact ((done tag).leftRight ((done live).leftRight (done c))).raise (by omega)
  have g : Pf Γ (plan.atRow (powerSlots w u) r) (d+60) := by
    simp only [BoundedName.Test.atRow,plan,filterTest,testMap]
    exact p ((testSize ..).trans (by decide))
  exact pad (h.table.put l g) (by omega)

theorem Filtered.contributes (h : Filtered Γ w u J z) (F : CheckRank.Frame Γ θ J)
    (l : Pf Γ (.mem b J) (2^244)) (live : Pf Γ (named w b) (2^244))
    (c : Pf Γ (coverAt w b u) (2^244)) : Pf Γ (Graph.contributes b z) (2^244+1414) := by
  let P := Graph.tag b.succ 0
  have i := Order.added P Γ
  have t : Pf (P :: Γ.map (rename Fin.succ)) P (2^244) := get List.mem_cons_self
  have a := F.map i
  have low := CheckRank.tagIn (d:=2^244) a.ground (pad a.reg (by decide))
    (pad a.lev (by decide)) (carry i l) t
  have k := (h.map i).put (d:=2^244+1280) (b:=b.succ) (r:=0) low
    (pad t (by decide)) (pad (carry i live) (by decide)) (pad (carry i c) (by decide))
  exact (done k).imp.all (of_decide_eq_true rfl)

theorem Filtered.activate (h : Filtered Γ w u J z) (F : CheckRank.Frame Γ θ J)
    (pair : Order.pairLaw n ∈ Γ) (zero : Pf Γ (ex (empty 0)) 512)
    (l : Pf Γ (.mem b J) (2^244)) (live : Pf Γ (named w b) (2^244))
    (c : Pf Γ (coverAt w b u) (2^244)) (t : Fin n) :
    Pf Γ (Atoms.EqLogic.active w t b z) (2^246) := by
  let C := Graph.contributes b z
  have E := F.ground.equality.push C
  have k := Graph.activate (u:=b) (y:=b) (z:=z) w t E (.tail _ pair)
    (Order.extra _ zero) (pad (E.refl b) (by decide)) (get List.mem_cons_self)
  exact pad (k.inlineProof (h.contributes F l live c)) (by decide)

end Power
end Q5Bounds.Frontend.SetProof.Search.Reflection.Operation.Forward.Joint.Lookup.Listing
end
