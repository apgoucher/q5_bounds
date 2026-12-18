import Q5Bounds.Q5.Lower.Frontend.CodeHeadShortTable
import Q5Bounds.Q5.Lower.Frontend.CodePermutationBase
import Q5Bounds.Q5.Lower.Frontend.CodeJointFilterLink

/-! # Inspecting an activated comparison row

The candidate in the separation test is exactly the pair in the
activation certificate. Pair injectivity identifies both the check
and the singleton label. The latter gives the actual edge to the tag.
-/
set_option pp.maxSteps 2500
noncomputable section
namespace Q5Bounds.Frontend.SetProof.HeadForcing
open Q5Bounds.Q5.Lower
open LaverWA0 VonNeumannArithmetic
open CodeInduction CodeInduction.ForcedFinish
open SetArithmetic (rename two three)
open GraphKit (depth)
open Force (Pf K Site get pad ap carry comp checkAt edge carryEdge carryValid)
open Atoms.EqLogic (eqAt memAt carryEq carryActive)
open Foundation (carryMem)
open GraphCollect.Assemble.Gap.Early.Index.DC.First
open Q5Bounds.Theory (ordinalFormula)
open Q5Bounds.Choice (seqFormula)
open Decide (carryCheck)
open Decide.Graph (carryPair)
open Search.Reflection.Operation.Forward.Joint.Lookup.Listing.BoundedName (Table)
open private lower from Q5Bounds.Q5.Lower.Frontend.CodeSiteRankDown
namespace Dependent.Transition
variable {n m d h e : Nat} {Γ : List (HF.Formula n)} {Δ : List (HF.Formula m)}
  {w : Site n} {f : Fin n → Fin m}
  {p q z s i κ I X Y R B V H L U J T t b y a : Fin n}

namespace Short
open GraphKit.Orders (cutF)
open GraphKit (depth_rename)
open private Line.rename_comp from Q5Bounds.Q5.Lower.Frontend.CodeLineTheory
variable {W : Site n} {v u r x c l F : Fin n}

namespace Comparison
open Search.Reflection.Operation.Forward.Joint
open Search.Reflection.Operation.Forward.Joint.Lookup.Listing
open GraphKit (depth_and depth_ex)
open Order.Compose (Hit Goal done)
open private Line.rename_and Line.rename_ex from Q5Bounds.Q5.Lower.Frontend.CodeLineTheory
variable {j k u' v' g a' b' : Fin n}
local notation "op" => VonNeumannArithmetic.ordered

open Greatest.Permutation (pairInj changeFirst)

private theorem observations (a : Hit Γ (fields w W F κ r c l p s x y u v) 0) :
    Arc Γ w W F κ p x y (2^242) := by
  unfold fields at a
  have h := a.right.right.right
  have left := h.left
  have right := h.right.left
  have send := h.right.right
  unfold side at left right
  refine ⟨pad left.left.left.pf (by decide),pad right.left.left.pf (by decide),
    ⟨u,pad left.left.right.pf (by decide),pad left.right.left.pf (by decide),
      pad left.right.right.pf (by decide)⟩,
    ⟨v,pad right.left.right.pf (by decide),pad right.right.left.pf (by decide),
      pad right.right.right.pf (by decide)⟩,?_⟩
  intro m Δ f j t vt tx tp
  have test := send.map j
  rw [underMap] at test
  unfold under at test
  exact pad ((((test.atSlot t).ap vt).ap tx).ap tp).pf (by decide)

theorem identify (E : Order.EqEnv Γ)
    (pr : Pf Γ (op c l r) 72) (tag0 : Pf Γ (doubleton p p l) 72) (h : Pf Γ (checkAt c s) 96)
    (pair : Pf Γ (op b t r) 24) (mark : Pf Γ (Filter.mark w q t) 24) :
    Pf Γ (edge w q p) 20000 ∧ Pf Γ (checkAt b s) 14000 := by
  obtain ⟨name,label⟩ := pairInj E pr pair
  have tag : Pf Γ (doubleton p p t) 14000 := by
    have z := changeFirst (k:=1) E (doubleton 1 1 0) (of_decide_eq_true rfl)
      (fun _ => p) label (e:=72) tag0
    exact pad z (by decide)
  have v := Filter.link (w:=w) (q:=q) (r:=p) (z:=t)
    (E.push (doubleton p p t)) (Order.extra _ mark) (get List.mem_cons_self)
  have d : Pf Γ (rename (Fin.cases c (fun _ : Fin 1 => s)) (checkAt 0 1)) 96 := by
    rw [Decide.renCheck]
    exact h
  have z := changeFirst E (checkAt 0 1) ((Decide.checkDepth ..).trans (by decide))
    (fun _ : Fin 1 => s) name d
  rw [Decide.renCheck] at z
  exact ⟨pad (v.inlineProof tag) (by decide),pad z (by decide)⟩

theorem present (C : Rules Γ w) (route : Preserves Γ w W) (vq : Pf Γ (Force.valid w q) 512)
    (pair : Pf Γ (op b t r) 24) (mark : Pf Γ (Filter.mark w q t) 24)
    (a : Hit Γ (fields w W F κ r c l p s x y u v) 0) :
    Pf Γ (checkAt b s) 14000 ∧ Arc Γ w W F κ q x y (2^244) := by
  have arc := observations a
  unfold fields at a
  obtain ⟨h,check⟩ := identify C.E a.right.left.left.pf a.right.left.right.pf
    a.right.right.left.right.pf pair mark
  have full := arc.down C.O route (pad a.right.right.left.left.pf (by decide)) vq (pad h (by decide))
  obtain ⟨i,ci,vi,pi⟩ := full.first
  obtain ⟨j,cj,vj,pj⟩ := full.second
  exact ⟨check,full.left,full.right,⟨i,ci,vi,pad pi (by decide)⟩,
    ⟨j,cj,vj,pad pj (by decide)⟩,fun k r vr rx rp => pad (full.below k r vr rx rp) (by decide)⟩
end Comparison
end Short
end Dependent.Transition
end Q5Bounds.Frontend.SetProof.HeadForcing
end

