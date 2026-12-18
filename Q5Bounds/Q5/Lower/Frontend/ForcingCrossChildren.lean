import Q5Bounds.Q5.Lower.Frontend.ForcingCrossClaimChild

/-! # Using the child of the induction variable in either inclusion -/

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

private theorem swapped (s : Scope Γ Ω α R S y)
    (live : Pf Γ (Force.valid A p) (2*T))
    (h : Pf Γ (eqAt A p x z) d) :
    Pf Γ (eqAt A p z x) (max (2*T) d+6) := by
  let V := Force.valid A p
  let Q := eqAt A p x z
  let Ξ := Q :: V :: Γ
  have j : Force.extend id Γ Ξ := comp (push Γ V) (push _ Q)
  have law : Atoms.EqLogic.Expansion Ξ A := expansion (s.map j) A
  have v : Pf Ξ V 512 := get (.tail _ List.mem_cons_self)
  have t := Atoms.EqLogic.split (x:=x) (y:=z) law v (get List.mem_cons_self)
  have r := Atoms.EqLogic.merge law v (pad t.2 (by decide)) (pad t.1 (by decide))
  have b := shortCut (extra V h) (pad r (show 2^241+30 ≤ max (2*T) d by unfold T; omega))
    (small (Atoms.EqLogic.eqDepth ..)) (small (Atoms.EqLogic.eqDepth ..)) (by omega)
  exact shortCut live b (of_decide_eq_true rfl) (small (Atoms.EqLogic.eqDepth ..)) (by omega)

private theorem reverseHit (s : Scope Γ Ω α R S x)
    (ih : Pf Γ (priorAt α R S x) 0) (pt : Point Γ α p c)
    (nu : Pf Γ (.mem u S) (2*T)) (act : Pf Γ (Atoms.EqLogic.active A q z x) T) :
    Hit Γ (iffF (eqAt (targetSite α) p z u) (eqAt (sourceSite α R S) c z u)) (2*T+14) := by
  let Q := Atoms.EqLogic.active A q z x
  have j := push Γ Q
  have h := predecessor (A:=A) (p:=q) (z:=z) (s.map j) (extra Q ih) (get List.mem_cons_self)
  have k := specializeP (x:=z) (z:=u) (comp s.introHead j) h
    (extra Q (s.activeName act)) (extra Q nu) (pt.map j)
  exact ⟨shortCut act k.pf (small (Atoms.EqLogic.activeDepth ..)) k.size (by decide),k.size⟩

theorem reverseChildren (s : Scope Γ Ω α R S x) (t : Scope Γ Ω α R S y)
    (ih : Pf Γ (priorAt α R S x) 0) (act : Pf Γ (Atoms.EqLogic.active A q u y) 0) :
    Children Γ α R S u x := by
  have nu := t.activeName (pad act (by decide))
  constructor
  · intro m Δ f j p c z pt a eq
    have b := s.map j
    have k := reverseHit (u:=f u) b (priorMap j ih) pt (carry j nu) a
    have vc := validCutAt b.introHead pt.live pt.cut
    have h := swapped (A:=targetSite (f ∘ α)) (p:=p) b (pad pt.live (by decide)) eq
    exact pad (swapped (A:=sourceSite (f ∘ α) (f R) (f S)) (p:=c) b vc (ap k.left.pf h)) (by decide)
  · intro m Δ f j p c z pt a eq
    have b := s.map j
    have k := reverseHit (u:=f u) b (priorMap j ih) pt (carry j nu) a
    have vc := validCutAt b.introHead pt.live pt.cut
    have h := swapped (A:=sourceSite (f ∘ α) (f R) (f S)) (p:=c) b vc eq
    exact pad (swapped (A:=targetSite (f ∘ α)) (p:=p) b (pad pt.live (by decide)) (ap k.right.pf h)) (by decide)

/-- The variable to which induction applies may be either argument of inclusion. -/
theorem childrenOfSide (s : Scope Γ Ω α R S x) (t : Scope Γ Ω α R S y)
    (ih : Pf Γ (priorAt α R S x) 0) (side : Atoms.EqLogic.Side x y a b)
    (act : Pf Γ (Atoms.EqLogic.active A q u a) 0) : Children Γ α R S u b := by
  rcases side with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
  · exact forwardChildren s t ih act
  · exact reverseChildren s t ih act

end Literal
end Q5Bounds.Frontend.SetProof.Order.Compose.Joint.Ordinals
end
