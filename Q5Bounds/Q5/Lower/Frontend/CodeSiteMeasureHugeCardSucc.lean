import Q5Bounds.Q5.Lower.Frontend.CodeSiteMeasureReturnRules

/-! # Successor and its bounded membership test in the cut -/
noncomputable section
namespace Q5Bounds.Frontend.SetProof.Search.Reflection.Operation.Forward.Joint.Lookup.Listing.Collection
open Q5Bounds.Q5.Lower
open LaverWA0 VonNeumannArithmetic
open CodeInduction CodeInduction.ForcedFinish
open SetArithmetic (rename two three)
open GraphKit (depth)
open GraphKit.Orders (edgeF cutF carrierF)
open Order.Compose (done Hit Goal)
open Order.Compose.Joint.Ordinals
open Force (Pf T K Site valid named get pad ap carry comp carryValid carryEdge carryTr tr edge N)
open Decide
open Measure.Pinned (targetSite sourceSite)
open Prepared.Bearing.HeadSite (expanded)
open private Line.rename_comp from Q5Bounds.Q5.Lower.Frontend.CodeLineTheory
open private basis from Q5Bounds.Q5.Lower.Frontend.CodeSiteRankDown
open private Line.Ground.depth_bound from Q5Bounds.Q5.Lower.Frontend.CodeLineGround

variable {n m d h k r : Nat} {Γ : List (HF.Formula n)} {Δ : List (HF.Formula m)}
  {f : Fin n → Fin m} {Ω : List (HF.Formula 1)} {α : Fin 19 → Fin n}
  {W L M S D x y z p c q u t b : Fin n} {A B : HF.Formula r} {σ : Fin r → Fin n}
attribute [local irreducible] tr

namespace Cross

open Atoms.EqLogic (memAt eqAt carryEq)
open Foundation (carryMem)
open private atomicAt from Q5Bounds.Q5.Lower.Frontend.CodeSiteRankTrans
open private Union.botAt from Q5Bounds.Q5.Lower.Frontend.CodeSiteRankUnionIntro
attribute [local irreducible] memAt eqAt
variable {w : Site n} {i j l : Fin r} {G : HF.Formula (r+1)}

open private Force.trRename from Q5Bounds.Q5.Lower.Frontend.CodeSetForceProof

open private LaverWA0.VonNeumannArithmetic.inductiveSet from Q5Bounds.Theory.VonNeumannArithmetic
open private Cross.split Cross.merge from Q5Bounds.Q5.Lower.Frontend.CodeSiteRankCollectionPair

private theorem guardSuccMember (i : Fin r) : Guard (orF (.mem 0 i.succ) (.eq 0 i.succ)) := by
  intro n Γ α D S p x σ k hk s ns v _ yes go
  have no : Pf Γ (tr (targetSite α) p (Fin.cases x σ) (N (.mem 0 i.succ))) (k+210) := by
    refine belowI (d:=k+200) (of_decide_eq_true rfl) ?_
    intro m Δ f l q vq qp mem
    rw [Union.botAt]
    rw [atomicAt] at mem
    have a := s.map l
    have refl := Force.self a.last.order (pad vq (by decide))
    refine pad (Foundation.witness (k:=k+3) (x:=f x) (y:=f (σ i)) mem
      (pad vq (by decide)) refl ?_) (by unfold T at *; omega)
    intro b Ξ g j r y vr rq act eq
    have lj := comp l j
    have rp := Collection.nextEdge (s.map lj).last (carryValid j vq) vr
      (pad (carryValid lj v) (by decide)) rq (carryEdge j qp)
    have child := (s.map lj).child (p:=r) (y:=y) (carry lj (ns i)) act
    let P := HF.Formula.mem y (g (f S))
    have o := Force.addContext Ξ P
    have bad := go (comp lj o) r y (Order.extra P vr) (Order.extra P rp)
      (get List.mem_cons_self) (Order.extra P eq)
    exact (child.cut bad).enlarge (of_decide_eq_true rfl) (by unfold T at *; omega)
  have refl := Force.self s.last.order (pad v (by decide))
  have right := Force.mp (a:=N (.mem 0 i.succ)) (b:=.eq 0 i.succ)
    (e:=k+210) (of_decide_eq_true rfl) yes (pad v (by unfold T at hk; omega))
    (pad refl (by unfold T at hk ⊢; omega)) no
  rw [eqTr] at right
  let P := eqAt (targetSite α) p x (σ i)
  have l := Force.addContext Γ P
  have bad := go l p (σ i) (Order.extra P v) (pad (Order.extra P refl) (by decide))
    (Order.extra P (ns i)) (get List.mem_cons_self)
  apply (right.cut bad).enlarge _ (by unfold T at hk ⊢; omega)
  have sm : depth (eqAt (targetSite α) p (Fin.cases x σ 0)
      (Fin.cases x σ i.succ)) ≤ 86 := Atoms.EqLogic.eqDepth ..
  simp only [price,K,depth]
  omega

private theorem upSuccMember (i : Fin r) : Up (orF (.mem 0 i.succ) (.eq 0 i.succ)) (9*T) := by
  intro n Γ α D S p c σ s pt ns yes
  exact pad (upImp (downNot (upMem 0 i.succ) (of_decide_eq_true rfl))
    (upEq 0 i.succ) (of_decide_eq_true rfl) s pt ns yes) (by decide)

private theorem downSuccMember (i : Fin r) : Down (orF (.mem 0 i.succ) (.eq 0 i.succ)) (9*T) := by
  intro n Γ α D S p c σ s pt ns yes
  exact pad (downImp (upNot (downMem 0 i.succ) (of_decide_eq_true rfl))
    (downEq 0 i.succ) (of_decide_eq_true rfl) s pt ns yes) (by decide)

theorem upSucc (i l : Fin r) : Up (VonNeumannArithmetic.successor i l) (35*T) := by
  intro n Γ α D S p c σ s pt ns yes
  let G : HF.Formula (r+1) := .mem 0 l.succ
  let H : HF.Formula (r+1) := orF (.mem 0 i.succ) (.eq 0 i.succ)
  have sm : depth (.all (andF (G.imp H) (H.imp G))) ≤ 1000 := of_decide_eq_true rfl
  obtain ⟨a,b⟩ := Cross.split s.old (s.valid pt) sm yes
  have m : Up (.all (G.imp H)) (33*T) :=
    Up.raise (upGuard (guardMem l) (downMem 0 l.succ) (upSuccMember i)
      (of_decide_eq_true rfl)) (by decide)
  have t : Up (.all (H.imp G)) (33*T) :=
    Up.raise (upGuard (guardSuccMember i) (downSuccMember i) (upMem 0 l.succ)
      (of_decide_eq_true rfl)) (by decide)
  exact pad (Cross.merge s.last.order pt.live sm (m.take (of_decide_eq_true rfl) s pt ns a)
    (t.take (of_decide_eq_true rfl) s pt ns b)) (by decide)

theorem downSucc (i l : Fin r) : Down (VonNeumannArithmetic.successor i l) (10*T) := by
  intro n Γ α D S p c σ s pt ns yes
  exact pad (downAll (downAnd
    (downImp (upMem 0 l.succ) (downSuccMember i) (of_decide_eq_true rfl))
    (downImp (upSuccMember i) (downMem 0 l.succ) (of_decide_eq_true rfl))
    (of_decide_eq_true rfl)) (of_decide_eq_true rfl) s pt ns yes) (by decide)

end Cross
end Q5Bounds.Frontend.SetProof.Search.Reflection.Operation.Forward.Joint.Lookup.Listing.Collection
end
