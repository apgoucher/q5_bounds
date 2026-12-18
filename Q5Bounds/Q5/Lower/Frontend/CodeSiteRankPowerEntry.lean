import Q5Bounds.Q5.Lower.Frontend.CodeSiteRankPowerFilter
import Q5Bounds.Q5.Lower.Frontend.CodeSiteRankUnionDecodePair

/-! # Reading the coverage property of an observed child

First identify the child of the activated entry with the child named
by Separation. Transport the entire coverage property along that
ground equality, before specializing to a further active entry. -/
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

private theorem moveCover (E : Order.EqEnv Γ)
    (h : Pf Γ (.eq x y) 600) (c : Pf Γ (coverAt w x u) 48) :
    Pf Γ (coverAt w y u) 2000 := by
  let P := coverAt (w.map Fin.succ) 0 u.succ
  let ρ : Fin (n+1) → Fin n := Fin.cases x id
  let σ : Fin (n+1) → Fin n := Fin.cases y id
  have sz : depth P ≤ 90 := coverSize ..
  have a : ∀ i, Pf Γ (.eq (ρ i) (σ i)) 600 :=
    Fin.cases h fun j => pad (E.refl j) (by decide)
  have r : Pf Γ ((coverAt w x u).imp (coverAt w y u)) (600+69+12*depth P) :=
    E.substitute P (sz.trans (by decide)) ρ σ a
  exact pad (ap r c) (by omega)

private theorem opening {P : HF.Formula (n+1)} (_ : Hit Γ (ex P) d) :
    Force.extend Fin.succ Γ (P :: Γ.map (rename Fin.succ)) := Order.added P Γ

private theorem entryCover (E : Order.EqEnv Γ)
    (o : Pf Γ (op y c r) 24) (g : Hit Γ (test w u r) 51) :
    Pf Γ (coverAt w y u) 2096 := by
  unfold test at g
  have b := g.opened.left
  unfold Graph.tag at b
  have i := comp (opening g) (opening b)
  have o' := carry i o
  rw [Graph.orderedEq] at o'
  have a := (Union.Read.matchRow (E.map i) b.opened.right.pf o').1
  have d := carry (opening b) g.opened.right.right.pf
  rw [coverMap] at d
  have m := moveCover (E.map i) a d
  have q := b.elim (e:=2000) (p:=coverAt (w.map Fin.succ) y.succ u.succ)
    (done m) ((coverSize ..).trans (by decide))
  exact g.elim (e:=2048) (done q) ((coverSize ..).trans (by decide))

theorem Filtered.use (h : Filtered Γ w u J z) (E : Order.EqEnv Γ)
    (a : Pf Γ (Atoms.EqLogic.active w t y z) 512) :
    Pf Γ (coverAt w y u) 2192 := by
  refine h.table.readActive (d:=2096) a ((coverSize ..).trans (by decide)) ?_
  intro m Δ f i c r o _ _ ok
  rw [coverMap]
  simp only [BoundedName.Test.atRow,plan,filterTest,testMap] at ok
  exact entryCover (w:=w.map f) (u:=f u) (E.map i) o ok

theorem Filtered.compress (h : Filtered Γ w u J z) (E : Order.EqEnv Γ) :
    Union.Compress Γ w z u := by
  intro m Δ f i t y a vt p q
  have b := Hit.mk ((h.map i).use (E.map i) p) ((coverSize ..).trans (by decide))
  unfold coverAt at b
  have c : Hit Δ ((Force.valid (w.map f) t).imp
      ((Atoms.EqLogic.active (w.map f) t a y).imp (Atoms.EqLogic.active (w.map f) t a (f u)))) 2196 :=
    (b.atSlot t).atSlot a
  exact pad ((c.ap vt).ap q).pf (by decide)

end Power
end Q5Bounds.Frontend.SetProof.Search.Reflection.Operation.Forward.Joint.Lookup.Listing
end
