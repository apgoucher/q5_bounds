import Q5Bounds.Q5.Lower.Frontend.ForcingCrossMemberBase

/-! # A final membership test gives a witness below any early refinement -/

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
attribute [local irreducible] Force.tr Atoms.EqLogic.active
variable {A : Site n} {p q : Fin n}

namespace Literal

private theorem fromSample (a : Scope Γ Ω α R S y) (ih : Children Γ α R S x y)
    (vd : Pf Γ (.mem u (α 3)) T)
    (vr : Pf Γ (.mem r (α 14)) T) (rd : Pf Γ (entry (α 15) r u) T)
    (vs : Pf Γ (.mem s (α 14)) T) (sr : Pf Γ (entry (α 15) s r) T)
    (act : Pf Γ (Atoms.EqLogic.active (targetSite α) s z y) T)
    (eq : Pf Γ (eqAt (targetSite α) s x z) T)
    (no : Pf Γ (N (found (sourceSite α R S) u x y)) 0) :
    Pf Γ .bot (2*T+633) := by
  refine pad (a.withCut (d:=2*T+585) vs ?_) (by decide)
  intro m Δ f j c pt
  have b := a.map j
  have h := b.through (r:=f r) (u:=f u) pt (carry j vr) (carry j vd)
    (carry j sr) (carry j rd)
  have v := validCutAt b.introHead pt.live pt.cut
  have e := ih.down j (f s) c (f z) pt (carryActive j act) (carryEq j eq)
  have ac := activityDown (x:=f y) (u:=f z) b.introHead (pad b.desc (by decide))
    b.names pt.live pt.cut b.ny (carryActive j act)
  have n₀ := carry j no
  rw [N,rename,moveFound,rename] at n₀
  exact denyFound (A:=sourceSite (f ∘ α) (f R) (f S)) (p:=f u) (x:=f x) (y:=f y) n₀ v h ac e

private theorem fromLift (a : Scope Γ Ω α R S y) (ih : Children Γ α R S x y)
    (vd : Pf Γ (.mem u (α 3)) T)
    (vr : Pf Γ (.mem r (α 14)) T) (rd : Pf Γ (entry (α 15) r u) T)
    (rp : Pf Γ (entry (α 15) r p) T)
    (source : Pf Γ (memAt (targetSite α) p x y) T)
    (no : Pf Γ (N (found (sourceSite α R S) u x y)) 0) :
    Pf Γ .bot (2*T+793) := by
  refine pad (Foundation.witness (q:=r) (k:=2*T+633) source vr rp ?_) (by decide)
  intro m Δ f j s z vs sr act eq
  have n₀ := carry j no
  rw [N,rename,moveFound,rename] at n₀
  exact fromSample (s:=s) (z:=z) (r:=f r) (u:=f u) (a.map j) (ih.map j)
    (carry j vd) (carry j vr) (carry j rd) (pad vs (by decide)) (pad sr (by decide))
    (pad act (by decide)) (pad eq (by decide)) n₀

theorem memberDown (a : Scope Γ Ω α R S y) (ih : Children Γ α R S x y)
    (pt : Point Γ α p c) (source : Pf Γ (memAt (targetSite α) p x y) T) :
    Pf Γ (memAt (sourceSite α R S) c x y) (2*T+857) := by
  refine memberByRefutation (e:=2*T+841) _ _ _ _ ?_
  intro m Δ f j d vd dc no
  have b := a.map j
  refine pad (b.withJoint (u:=d) (d:=2*T+793) (pt.map j) dc ?_) (by decide)
  intro l Ξ g k r vr rp rd
  have n₀ := carry k no
  rw [N,rename,moveFound,rename] at n₀
  exact fromLift (r:=r) (u:=g d) (p:=g (f p)) (b.map k) ((ih.map j).map k)
    (carry k vd) vr rd rp (Foundation.carryMem (comp j k) source) n₀

end Literal
end Q5Bounds.Frontend.SetProof.Order.Compose.Joint.Ordinals
end
