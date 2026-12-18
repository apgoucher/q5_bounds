import Q5Bounds.Q5.Lower.Frontend.ForcingCrossChildren

/-! # Carrying an early inclusion to the final site -/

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

theorem onSide (s : Scope Γ Ω α R S a) (t : Scope Γ Ω α R S b)
    (ih : Pf Γ (priorAt α R S x) 0) (side : Atoms.EqLogic.Side x y a b)
    (act : Pf Γ (Atoms.EqLogic.active A q u a) 0) : Children Γ α R S u b := by
  rcases side with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
  · exact forwardChildren s t ih act
  · exact reverseChildren t s ih act

/-- Cut in the three tests at an active child before using the small inclusion rules. -/
theorem withMember (inc : Pf Γ (included A p a b) Atoms.EqLogic.H)
    (v : Pf Γ (Force.valid A q) (2*T)) (e : Pf Γ (Force.edge A q p) (2*T+32))
    (act : Pf Γ (Atoms.EqLogic.active A q u a) (2*T+221))
    (hi : 2*T+221 ≤ d)
    (go : ∀ {Δ : List (HF.Formula n)}, Force.extend id Γ Δ →
      Pf Δ (memAt A q u b) T → Pf Δ .bot d) : Pf Γ .bot (d+9) := by
  let V := Force.valid A q
  let L := Force.edge A q p
  let X := Atoms.EqLogic.active A q u a
  let Ξ := X :: L :: V :: Γ
  have j : Force.extend id Γ Ξ := comp (comp (push Γ V) (push _ L)) (push _ X)
  have h := atLower (extra X (extra L (extra V inc)))
    (q:=q) (get (.tail _ (.tail _ List.mem_cons_self))) (get (.tail _ List.mem_cons_self))
  have k := go j (pad (atChild (z:=u) h (get List.mem_cons_self)) (by decide))
  have l := shortCut (extra L (extra V act)) k (small (Atoms.EqLogic.activeDepth ..))
    (of_decide_eq_true rfl) hi
  have m := shortCut (extra V e) l (of_decide_eq_true rfl) (of_decide_eq_true rfl) (by omega)
  exact shortCut v m (of_decide_eq_true rfl) (of_decide_eq_true rfl) (by omega)

private theorem liftAt (s : Scope Γ Ω α R S a) (t : Scope Γ Ω α R S b)
    (ih : Children Γ α R S u b) (pt : Point Γ α p c)
    (inc : Pf Γ (included (sourceSite α R S) c a b) Atoms.EqLogic.H)
    (v : Pf Γ (.mem r (α 14)) T) (rp : Pf Γ (entry (α 15) r p) T)
    (act : Pf Γ (Atoms.EqLogic.active (targetSite α) r u a) T)
    (no : Pf Γ (N (memAt (targetSite α) r u b)) 0) : Pf Γ .bot (2*T+975) := by
  refine pad (s.withCut (p:=r) (d:=2*T+927) v ?_) (by decide)
  intro m Δ f j z zpt
  have g := s.map j
  have vz := validCutAt g.introHead zpt.live zpt.cut
  have cz := monotoneCut g.introHead (pad g.desc (by decide)) (pt.map j).live
    (pt.map j).cut zpt.live zpt.cut (carry j rp)
  have ac := activityDown (u:=f u) (x:=f a) g.introHead (pad g.desc (by decide)) g.names
    zpt.live zpt.cut g.ny (carryActive j act)
  refine withMember (A:=sourceSite (f ∘ α) (f R) (f S)) (q:=z) (u:=f u)
    (d:=2*T+918) (carryIncl j inc) vz cz ac (by decide) ?_
  intro Ξ k m₀
  have yes := memberUp ((t.map j).map k) ((ih.map j).map k) (zpt.map k) m₀
  have n₀ := carry (comp j k) no
  rw [N,rename,Atoms.EqLogic.renMem,rename] at n₀
  exact ap n₀ yes

theorem introduceIncl (A : Site n) (p a b : Fin n)
    (go : ∀ {m} {Δ : List (HF.Formula m)} {f : Fin n → Fin m}, Force.extend f Γ Δ →
      ∀ r u, Pf Δ (Force.valid (A.map f) r) 0 → Pf Δ (Force.edge (A.map f) r (f p)) 0 →
      Pf Δ (Atoms.EqLogic.active (A.map f) r u (f a)) 0 →
      Pf Δ (memAt (A.map f) r u (f b)) d) : Pf Γ (included A p a b) (d+14) := by
  have i := comp (liftLower Γ A p) (liftChild _ (A.map Fin.succ) 0 a.succ)
  refine introLower (d:=d+6) (introChild (d:=d) ?_)
  exact go i 1 0 (get (.tail _ (.tail _ List.mem_cons_self))) (get (.tail _ List.mem_cons_self))
    (get List.mem_cons_self)

theorem inclUp (s : Scope Γ Ω α R S a) (t : Scope Γ Ω α R S b)
    (ih : Pf Γ (priorAt α R S x) 0) (side : Atoms.EqLogic.Side x y a b)
    (pt : Point Γ α p c) (inc : Pf Γ (included (sourceSite α R S) c a b) Atoms.EqLogic.H) :
    Pf Γ (included (targetSite α) p a b) (2*T+999) := by
  refine introduceIncl (d:=2*T+985) _ _ _ _ ?_
  intro m Δ f j r u v rp act
  have g := s.map j
  have l := t.map j
  have k := onSide g l (priorMap j ih) (side.map f) act
  let M := memAt (targetSite (f ∘ α)) r u (f b)
  have i := push Δ (N M)
  have bad := liftAt (r:=r) (u:=u) (g.map i) (l.map i) (k.map i) ((pt.map j).map i)
    (extra (N M) (carryIncl j inc)) (pad (extra (N M) v) (by decide))
    (pad (extra (N M) rp) (by decide)) (pad (extra (N M) act) (by decide)) (get List.mem_cons_self)
  have sm : depth M ≤ 86 := Atoms.Mem.memDepth ..
  apply bad.impI.classical.enlarge _ le_rfl
  simp only [price,depth,K]
  omega

end Literal
end Q5Bounds.Frontend.SetProof.Order.Compose.Joint.Ordinals
end
