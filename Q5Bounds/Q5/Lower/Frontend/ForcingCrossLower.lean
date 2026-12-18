import Q5Bounds.Q5.Lower.Frontend.ForcingCrossLowerHit

/-! # The cut of a valid final condition preserves inclusion of literal names -/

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

private theorem deny (s : Scope Γ Ω α R S a) (t : Scope Γ Ω α R S b)
    (ih : Children Γ α R S u b) (pt : Point Γ α p c)
    (inc : Pf Γ (included (targetSite α) p a b) Atoms.EqLogic.H)
    (vc : Pf Γ (.mem c (α 3)) 0) (vd : Pf Γ (.mem w (α 3)) 0) (dc : Pf Γ (entry R w c) 0)
    (act : Pf Γ (Atoms.EqLogic.active (sourceSite α R S) w u a) 0)
    (ve : Pf Γ (.mem v (α 3)) 0) (ed : Pf Γ (entry R v w) 0)
    (no : Pf Γ (tr (sourceSite α R S) v (two u b) (N (.mem 0 1))) 0) :
    Pf Γ .bot (2*T+973) := by
  have o := earlyPreorder s.introHead s.car s.desc S
  have ec := transAt (p:=c) (q:=w) (u:=v) o (pad vc (by decide)) (pad vd (by decide))
    (pad ve (by decide)) (pad ed (by decide)) (pad dc (by decide))
  refine pad (s.withJoint (u:=v) (d:=2*T+925) pt (pad ec (by decide)) ?_) (by decide)
  intro m Δ f j r vr rp re
  refine pad ((s.map j).withCut (p:=r) (d:=2*T+877) vr ?_) (by decide)
  intro l Ξ g k z zpt
  have h := comp j k
  exact atJoint (w:=g (f w)) (u:=g (f u)) (v:=g (f v)) (p:=g (f p))
    ((s.map j).map k) ((t.map j).map k) ((ih.map j).map k) zpt
    (carryIncl h inc) (carry h vd) (carryActive h act) (carry h ve)
    (carry h ed) (carry k rp) (carry k re) (carryTwo h no)

private theorem lowerAt (s : Scope Γ Ω α R S a) (t : Scope Γ Ω α R S b)
    (ih : Children Γ α R S u b) (pt : Point Γ α p c)
    (inc : Pf Γ (included (targetSite α) p a b) Atoms.EqLogic.H)
    (vc : Pf Γ (.mem c (α 3)) 0) (vd : Pf Γ (.mem w (α 3)) 0) (dc : Pf Γ (entry R w c) 0)
    (act : Pf Γ (Atoms.EqLogic.active (sourceSite α R S) w u a) 0) :
    Pf Γ (memAt (sourceSite α R S) w u b) (2*T+984) := by
  let E := sourceSite α R S
  have reg := Atoms.memRegularAt (earlyPreorder s.introHead s.car s.desc S) w u b
  refine ap (e:=2*T+983) (ap reg vd) ?_
  refine Force.impI (Γ:=Γ) (w:=E) (p:=w) (σ:=two u b) (a:=N (.mem 0 1))
    (b:=.bot) (d:=2*T+973) (by decide) ?_
  rw [tr,Superhuge.GroundTransfer.Restricted.translate]
  have j := Force.intoBelow Γ E w (two u b) (N (.mem 0 1))
  refine deny (w:=w.succ) (u:=u.succ) (v:=0) (s.map j) (t.map j) (ih.map j) (pt.map j)
    (carryIncl j inc) (carry j vc) (carry j vd) (carry j dc) (carryActive j act)
    (get (.tail _ (.tail _ List.mem_cons_self))) (get (.tail _ List.mem_cons_self)) ?_
  rw [← SetArithmetic.two_map Fin.succ]
  exact get List.mem_cons_self

theorem inclDown (s : Scope Γ Ω α R S a) (t : Scope Γ Ω α R S b)
    (ih : Pf Γ (priorAt α R S x) 0) (side : Atoms.EqLogic.Side x y a b)
    (pt : Point Γ α p c) (vc : Pf Γ (.mem c (α 3)) 0)
    (inc : Pf Γ (included (targetSite α) p a b) Atoms.EqLogic.H) :
    Pf Γ (included (sourceSite α R S) c a b) (2*T+998) := by
  refine introduceIncl (d:=2*T+984) _ _ _ _ ?_
  intro m Δ f j r u v rp act
  have k := onSide (s.map j) (t.map j) (priorMap j ih) (side.map f) act
  exact lowerAt (w:=r) (u:=u) (s.map j) (t.map j) k (pt.map j)
    (carryIncl j inc) (carry j vc) v rp act

end Literal
end Q5Bounds.Frontend.SetProof.Order.Compose.Joint.Ordinals
end
