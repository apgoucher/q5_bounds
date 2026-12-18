import Q5Bounds.Q5.Lower.Frontend.CodeSiteRankCollectionOver

/-! # Ascending doubletons, graph entries and bounds -/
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

variable {G H : HF.Formula (r+1)} {w : Site n}

private theorem split (L : Force.Laws Γ w) (v : Pf Γ (Force.valid w p) (2*T))
    (sm : depth (.all (andF G H)) ≤ 1000)
    (yes : Pf Γ (tr w p σ (.all (andF G H))) 512) :
    Pf Γ (tr w p σ (.all G)) (4*T) ∧ Pf Γ (tr w p σ (.all H)) (4*T) := by
  let P := Force.valid w p
  have i := Force.addContext Γ P
  have vp : Pf (P :: Γ) P 512 := get List.mem_cons_self
  have src := Order.extra P yes
  have sx := sm
  rw [depth,GraphKit.depth_and] at sx
  constructor
  · refine pad (Deriv.inlineProof (d:=2*T) ?_ v) (by decide)
    refine pad (forallI (d:=T+82000) (by rw [depth]; unfold Force.B;omega) ?_) (by decide)
    intro m Δ f j x nx
    have arg := Force.allE (sm.trans (by decide)) (carryTr j src) nx
    exact pad (firstAt (L.map (comp i j)) (carryValid j vp) (by omega) (by omega) arg) (by decide)
  · refine pad (Deriv.inlineProof (d:=2*T) ?_ v) (by decide)
    refine pad (forallI (d:=T+92000) (by rw [depth]; unfold Force.B;omega) ?_) (by decide)
    intro m Δ f j x nx
    have arg := Force.allE (sm.trans (by decide)) (carryTr j src) nx
    exact pad (secondAt (L.map (comp i j)) (carryValid j vp) (by omega) (by omega) arg) (by decide)

private theorem merge (L : Force.Laws Γ w) (v : Pf Γ (Force.valid w p) T)
    (sm : depth (.all (andF G H)) ≤ 1000)
    (a : Pf Γ (tr w p σ (.all G)) d) (b : Pf Γ (tr w p σ (.all H)) d) :
    Pf Γ (tr w p σ (.all (andF G H))) (T + max d T + 9200) := by
  let P := Force.valid w p
  have i := Force.addContext Γ P
  have vp : Pf (P :: Γ) P 512 := get List.mem_cons_self
  have sx := sm
  rw [depth,GraphKit.depth_and] at sx
  refine pad (Deriv.inlineProof (d:=max d T+9190) ?_ v) (by omega)
  refine pad (forallI (d:=max d T+9180) (sm.trans (by decide)) ?_) (by omega)
  intro m Δ f j x nx
  have l := Force.allE (u:=G) (by rw [depth]; unfold Force.B;omega) (carryTr (comp i j) a) nx
  have t := Force.allE (u:=H) (by rw [depth]; unfold Force.B;omega) (carryTr (comp i j) b) nx
  exact pad (Decide.both (L.map (comp i j)) (carryValid j vp) (by omega) (by omega)
    l t) (by unfold T; omega)

theorem upEither (i j : Fin r) : Up (orF (.eq 0 i.succ) (.eq 0 j.succ)) (9*T) := by
  intro n Γ α D S p c σ s pt ns yes
  exact pad (upImp (downNot (upEq 0 i.succ) (of_decide_eq_true rfl))
    (upEq 0 j.succ) (of_decide_eq_true rfl) s pt ns yes) (by decide)

theorem downEither (i j : Fin r) : Down (orF (.eq 0 i.succ) (.eq 0 j.succ)) (9*T) := by
  intro n Γ α D S p c σ s pt ns yes
  exact pad (downImp (upNot (downEq 0 i.succ) (of_decide_eq_true rfl))
    (downEq 0 j.succ) (of_decide_eq_true rfl) s pt ns yes) (by decide)

theorem upPair (i j l : Fin r) : Up (doubleton i j l) (35*T) := by
  intro n Γ α D S p c σ s pt ns yes
  let G : HF.Formula (r+1) := .mem 0 l.succ
  let H : HF.Formula (r+1) := orF (.eq 0 i.succ) (.eq 0 j.succ)
  have sm : depth (.all (andF (G.imp H) (H.imp G))) ≤ 1000 := of_decide_eq_true rfl
  obtain ⟨a,b⟩ := split s.old (s.valid pt) sm yes
  have m : Up (.all (G.imp H)) (33*T) :=
    Up.raise (upGuard (guardMem l) (downMem 0 l.succ) (upEither i j)
      (of_decide_eq_true rfl)) (by decide)
  have t : Up (.all (H.imp G)) (33*T) :=
    Up.raise (upGuard (guardEither i j) (downEither i j) (upMem 0 l.succ)
      (of_decide_eq_true rfl)) (by decide)
  exact pad (merge s.last.order pt.live sm (m.take (of_decide_eq_true rfl) s pt ns a)
    (t.take (of_decide_eq_true rfl) s pt ns b)) (by decide)

theorem downPair (i j l : Fin r) : Down (doubleton i j l) (10*T) := by
  intro n Γ α D S p c σ s pt ns yes
  exact pad (downAll (downAnd
    (downImp (upMem 0 l.succ) (downEither i j) (of_decide_eq_true rfl))
    (downImp (upEither i j) (downMem 0 l.succ) (of_decide_eq_true rfl))
    (of_decide_eq_true rfl)) (of_decide_eq_true rfl) s pt ns yes) (by decide)

theorem upOrdered (i j l : Fin r) : Up (VonNeumannArithmetic.ordered i j l) (36*T) := by
  intro n Γ α D S p c σ s pt ns yes
  exact pad (upEx (upEx (upAnd (upPair i.succ.succ i.succ.succ 1)
    (upAnd (upPair i.succ.succ j.succ.succ 0) (upPair 1 0 l.succ.succ)
      (of_decide_eq_true rfl)) (of_decide_eq_true rfl))
      (of_decide_eq_true rfl)) (of_decide_eq_true rfl) s pt ns yes) (by decide)

theorem upEntry (l i j : Fin r) : Up (entry l i j) (37*T) := by
  intro n Γ α D S p c σ s pt ns yes
  exact pad (upEx (upAnd (upOrdered i.succ j.succ 0) (upMem 0 l.succ)
    (of_decide_eq_true rfl)) (of_decide_eq_true rfl) s pt ns yes) (by decide)

theorem upCollect (l i j : Fin r) : Up (Prepared.Tag.collectOn l i j) (38*T) := by
  intro n Γ α D S p c σ s pt ns yes
  exact pad (upGuard (guardMem i) (downMem 0 i.succ)
    (upEx (upAnd (upMem 0 j.succ.succ) (upEntry l.succ.succ 1 0)
      (of_decide_eq_true rfl)) (of_decide_eq_true rfl))
    (of_decide_eq_true rfl) s pt ns yes) (by decide)

theorem upBound : Up bound (39*T) := by
  intro n Γ α D S p c σ s pt ns yes
  exact pad (upEx (upAnd (upMem (r:=4) 0 3) (upCollect 1 2 0)
    (by decide)) (by decide) s pt ns yes) (by decide)

end Cross

end Q5Bounds.Frontend.SetProof.Search.Reflection.Operation.Forward.Joint.Lookup.Listing.Collection
end
