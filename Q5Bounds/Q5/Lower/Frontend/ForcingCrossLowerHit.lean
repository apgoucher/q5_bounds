import Q5Bounds.Q5.Lower.Frontend.ForcingCrossHigher

/-! # Refuting a forced negative membership test at the cut of a common refinement -/

noncomputable section
namespace Q5Bounds.Frontend.SetProof.Order.Compose.Joint.Ordinals
open Q5Bounds.Q5.Lower
open LaverWA0 VonNeumannArithmetic
open CodeInduction CodeInduction.ForcedFinish
open GraphKit (depth depth_rename depth_and depth_ex)
open Force (Pf K get ap pad carry comp T)
open SetArithmetic (rename two three)
open private Line.rename_and Line.rename_ex Line.rename_comp from Q5Bounds.Q5.Lower.Frontend.CodeLineTheory
open GraphKit.Orders (stepF regularF coordinateF inLevelF cutF dep_step
  dep_coord dep_cut dep_raw dep_in dep_triple dep_con dep_fire relationF dep_relation
  edgeF carrierF dep_edge dep_set)
open Prepared.Bearing.HeadSite
variable {n m d e : Nat} {Γ : List (HF.Formula n)} {Δ : List (HF.Formula m)}
  {x y z u v w g s t r a b c i j : Fin n} {f : Fin n → Fin m}
variable {α : Fin 19 → Fin n} {Ω : List (HF.Formula 1)} {R S : Fin n}
open private shortCut from Q5Bounds.Q5.Lower.Frontend.ForcingJointUnion
open Atoms.EqLogic (eqAt memAt carryEq carryActive)
open Atoms.Mem (found link moveFound)
open Force (N Site)
open Measure.Pinned (sourceSite targetSite)
open GraphKit.NameTests (nameSet)
variable {A E : Site n} {p q : Fin n}

namespace Literal

open Foundation.Chain (eval box)
open Atoms.EqLogic (renEq active Side)
open Line.Ground (beforeF)
open Foundation.Chain (viaActive carryEval)
attribute [local irreducible] Force.tr

open Atoms.EqLogic (included liftLower liftChild lower selectChild carryIncl atLower atChild
  introLower introChild)
attribute [local irreducible] Atoms.EqLogic.active

open Atoms.EqLogic (transAt carryTwo)
open Force (tr)

theorem atJoint (s : Scope Γ Ω α R S a) (t : Scope Γ Ω α R S b)
    (ih : Children Γ α R S u b) (pt : Point Γ α r z)
    (inc : Pf Γ (included (targetSite α) p a b) Atoms.EqLogic.H)
    (vd : Pf Γ (.mem w (α 3)) 0) (act : Pf Γ (Atoms.EqLogic.active (sourceSite α R S) w u a) 0)
    (ve : Pf Γ (.mem v (α 3)) 0) (ed : Pf Γ (entry R v w) 0)
    (rp : Pf Γ (entry (α 15) r p) T) (re : Pf Γ (entry (α 15) r v) T)
    (no : Pf Γ (tr (sourceSite α R S) v (two u b) (N (.mem 0 1))) 0) :
    Pf Γ .bot (2*T+877) := by
  let V := HF.Formula.mem z (α 3)
  let L := entry R z v
  let Ξ := L :: V :: Γ
  have j : Force.extend id Γ Ξ := comp (push Γ V) (push _ L)
  have g := s.map j
  have vz := validCutAt s.introHead pt.live pt.cut
  have ze := crossDown s.introHead (pad s.desc (by decide)) pt.live pt.cut
    (pad ve (by decide)) re
  have o := earlyPreorder g.introHead g.car g.desc S
  have zd := transAt (p:=w) (q:=v) (u:=z) o (pad (extra L (extra V vd)) (by decide))
    (pad (extra L (extra V ve)) (by decide)) (get (.tail _ List.mem_cons_self))
    (get List.mem_cons_self) (pad (extra L (extra V ed)) (by decide))
  unfold Atoms.EqLogic.active at act
  have e := Force.active_down (q:=w) (r:=z) (x:=u) (y:=a) o
    (pad (extra L (extra V vd)) (by decide)) (get (.tail _ List.mem_cons_self)) zd
    (pad (extra L (extra V act)) (by decide))
  have e' : Pf Ξ (Atoms.EqLogic.active (sourceSite α R S) z u a) T := by
    unfold Atoms.EqLogic.active
    exact pad e (by decide)
  have h := activityUp (u:=u) (x:=a) g.introHead (pad g.desc (by decide))
    (pt.map j).live (pt.map j).cut e'
  have bad : Pf Ξ .bot (2*T+871) := by
    refine withMember (q:=r) (u:=u) (d:=2*T+862) (extra L (extra V inc))
      (pad (pt.map j).live (by decide)) (pad (extra L (extra V rp)) (by decide)) h (by decide) ?_
    intro Δ k m
    have m' := memberDown ((t.map j).map k) ((ih.map j).map k) ((pt.map j).map k) m
    have h₀ := Force.mp (q:=z) (a:=.mem 0 1) (b:=.bot) (e:=2*T+857) (by decide)
      (carryTwo (comp j k) no) (carry k (get (Γ:=Ξ) (.tail _ List.mem_cons_self)))
      (Force.carryEdge k (get (Γ:=Ξ) List.mem_cons_self)) m'
    rw [tr,Superhuge.GroundTransfer.Restricted.translate] at h₀
    exact h₀
  have b := shortCut (extra V ze) bad (of_decide_eq_true rfl) (of_decide_eq_true rfl) (by decide)
  exact shortCut vz b (of_decide_eq_true rfl) (of_decide_eq_true rfl) (by decide)

end Literal
end Q5Bounds.Frontend.SetProof.Order.Compose.Joint.Ordinals
end
