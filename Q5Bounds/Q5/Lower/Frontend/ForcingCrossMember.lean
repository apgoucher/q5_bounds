import Q5Bounds.Q5.Lower.Frontend.ForcingCrossMemberDown

/-! # Persist both parts of an early hit to the cut of a common refinement -/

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

theorem expansion (a : Scope Γ Ω α R S y) (w : Site n) :
    Atoms.EqLogic.Expansion Γ w := by
  have data := graphInputs (collectionAtHead a.col)
  have sets : Atoms.Equation.Sets (setupTheory (insert Ω)) :=
    ⟨inputEquality _,inputPairing _,data.union,data.filter⟩
  intro m Δ f j
  exact sets.expansionAt data.instances ((headClosed _).map a.introHead) w j

private theorem preserve (a : Scope Γ Ω α R S y) (ih : Children Γ α R S x y)
    (vu : Pf Γ (.mem u (α 3)) 512)
    (ac : Pf Γ (Atoms.EqLogic.active (sourceSite α R S) u z y) 512)
    (eq : Pf Γ (eqAt (sourceSite α R S) u x z) 512)
    (pt : Point Γ α t b) (vb : Pf Γ (.mem b (α 3)) 0)
    (bu : Pf Γ (entry R b u) 0) (tr : Pf Γ (entry (α 15) t r) T)
    (no : Pf Γ (N (found (targetSite α) r x y)) 0) : Pf Γ .bot (2*T+585) := by
  have o := earlyPreorder a.introHead a.car a.desc S
  have l := Atoms.EqLogic.persist o (expansion a _) u b x z
  have h := ap (ap (ap (ap l vu) vb) bu) eq
  unfold Atoms.EqLogic.active at ac
  have act := Force.active_down (x:=z) (y:=y) (q:=u) (r:=b) o vu
    (pad vb (by decide)) (pad bu (by decide)) ac
  have act' : Pf Γ (Atoms.EqLogic.active (sourceSite α R S) b z y) T := by
    unfold Atoms.EqLogic.active
    exact pad act (by decide)
  have e := ih.up (Force.sameContext Γ) t b z pt act' (pad h (by decide))
  have m := activityUp a.introHead (pad a.desc (by decide)) pt.live pt.cut act'
  exact denyFound (A:=targetSite α) (p:=r) (q:=t) (x:=x) (y:=y) (z:=z)
    no (pad pt.live (by decide)) (pad tr (by decide)) m e

private theorem atCommon (a : Scope Γ Ω α R S y) (ih : Children Γ α R S x y)
    (vu : Pf Γ (.mem u (α 3)) 512)
    (ac : Pf Γ (Atoms.EqLogic.active (sourceSite α R S) u z y) 512)
    (eq : Pf Γ (eqAt (sourceSite α R S) u x z) 512)
    (pt : Point Γ α t b) (tu : Pf Γ (entry (α 15) t u) T)
    (tr : Pf Γ (entry (α 15) t r) T)
    (no : Pf Γ (N (found (targetSite α) r x y)) 0) : Pf Γ .bot (2*T+591) := by
  let A := HF.Formula.mem b (α 3)
  let B := entry R b u
  let Ξ := B :: A :: Γ
  have j : Force.extend id Γ Ξ := comp (push Γ A) (push _ B)
  have v := validCutAt a.introHead pt.live pt.cut
  have l := crossDown a.introHead (pad a.desc (by decide)) pt.live pt.cut (pad vu (by decide)) tu
  have h := preserve (u:=u) (z:=z) (r:=r) (a.map j) (ih.map j)
    (extra B (extra A vu)) (extra B (extra A ac)) (extra B (extra A eq)) (pt.map j)
    (get (.tail _ List.mem_cons_self)) (get List.mem_cons_self)
    (extra B (extra A tr)) (extra B (extra A no))
  have w := shortCut (extra A l) h (of_decide_eq_true rfl) (of_decide_eq_true rfl) (by decide)
  exact shortCut v w (of_decide_eq_true rfl) (of_decide_eq_true rfl) (by decide)

private theorem liftSample (a : Scope Γ Ω α R S y) (ih : Children Γ α R S x y)
    (pt : Point Γ α r b) (vu : Pf Γ (.mem u (α 3)) 512)
    (ub : Pf Γ (entry R u b) 512)
    (ac : Pf Γ (Atoms.EqLogic.active (sourceSite α R S) u z y) 512)
    (eq : Pf Γ (eqAt (sourceSite α R S) u x z) 512)
    (no : Pf Γ (N (found (targetSite α) r x y)) 0) : Pf Γ .bot (2*T+687) := by
  refine pad (a.withJoint (d:=2*T+639) pt (pad ub (by decide)) ?_) (by decide)
  intro m Δ f j t vt tr tu
  refine pad ((a.map j).withCut (d:=2*T+591) vt ?_) (by decide)
  intro l Ξ g k c v
  have n₀ := carry (comp j k) no
  rw [N,rename,moveFound,rename] at n₀
  exact atCommon (u:=g (f u)) (z:=g (f z)) (r:=g (f r)) ((a.map j).map k)
    ((ih.map j).map k) (carry (comp j k) vu) (carryActive (comp j k) ac)
    (carryEq (comp j k) eq) v (carry k tu) (carry k tr) n₀

private theorem testEarly (a : Scope Γ Ω α R S y) (ih : Children Γ α R S x y)
    (pt : Point Γ α r b)
    (vb : Pf Γ (.mem b (α 3)) 0) (bc : Pf Γ (entry R b c) 0)
    (source : Pf Γ (memAt (sourceSite α R S) c x y) T)
    (no : Pf Γ (N (found (targetSite α) r x y)) 0) : Pf Γ .bot (2*T+847) := by
  refine pad (Foundation.witness (q:=b) (k:=2*T+687) source vb bc ?_) (by decide)
  intro m Δ f j u z vu ub act eq
  have n₀ := carry j no
  rw [N,rename,moveFound,rename] at n₀
  exact liftSample (u:=u) (z:=z) (a.map j) (ih.map j) (pt.map j) vu ub act eq n₀

private theorem testCut (a : Scope Γ Ω α R S y) (ih : Children Γ α R S x y)
    (p₀ : Point Γ α p c) (r₀ : Point Γ α r b)
    (rp : Pf Γ (entry (α 15) r p) T)
    (source : Pf Γ (memAt (sourceSite α R S) c x y) T)
    (no : Pf Γ (N (found (targetSite α) r x y)) 0) : Pf Γ .bot (2*T+853) := by
  let A := HF.Formula.mem b (α 3)
  let B := entry R b c
  let Ξ := B :: A :: Γ
  have j : Force.extend id Γ Ξ := comp (push Γ A) (push _ B)
  have v := validCutAt a.introHead r₀.live r₀.cut
  have l := monotoneCut a.introHead (pad a.desc (by decide)) p₀.live p₀.cut r₀.live r₀.cut rp
  have h := testEarly (c:=c) (a.map j) (ih.map j) (r₀.map j)
    (get (.tail _ List.mem_cons_self)) (get List.mem_cons_self)
    (extra B (extra A source)) (extra B (extra A no))
  have w := shortCut (extra A l) h (of_decide_eq_true rfl) (of_decide_eq_true rfl) (by decide)
  exact shortCut v w (of_decide_eq_true rfl) (of_decide_eq_true rfl) (by decide)

theorem memberUp (a : Scope Γ Ω α R S y) (ih : Children Γ α R S x y)
    (pt : Point Γ α p c) (source : Pf Γ (memAt (sourceSite α R S) c x y) T) :
    Pf Γ (memAt (targetSite α) p x y) (2*T+917) := by
  refine memberByRefutation (e:=2*T+901) _ _ _ _ ?_
  intro m Δ f j r vr rp no
  refine pad ((a.map j).withCut (p:=r) (d:=2*T+853) vr ?_) (by decide)
  intro l Ξ g k b v
  have n₀ := carry k no
  rw [N,rename,moveFound,rename] at n₀
  exact testCut ((a.map j).map k) ((ih.map j).map k) ((pt.map j).map k) v (carry k rp)
    (Foundation.carryMem (comp j k) source) n₀

end Literal
end Q5Bounds.Frontend.SetProof.Order.Compose.Joint.Ordinals
end
