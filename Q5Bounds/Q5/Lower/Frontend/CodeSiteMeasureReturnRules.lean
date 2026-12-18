import Q5Bounds.Q5.Lower.Frontend.CodeSiteMeasureReturnLogic

/-! A guarded binder may now pay for a fresh upper-stage power set. -/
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

namespace High
open Atoms.EqLogic (eqAt)
open private Union.botAt from Q5Bounds.Q5.Lower.Frontend.CodeSiteRankUnionIntro

variable {G H : HF.Formula (r+1)}
theorem overAll (a : Up G d) (sm : depth (.all G) ≤ 1000)
    (s : State Γ α D S) (pt : Literal.Point Γ α p c) (ns : Names Γ S σ)
    (yes : Pf Γ (tr (sourceSite α D S) c σ (.all G)) 512) :
    Over Γ α S p σ G (max d T+6) := by
  intro m Δ f i y l
  have t := Force.allE (x:=y) (sm.trans (by decide)) (carryTr i yes) l
  exact pad (a.take (by rw [depth] at sm;omega) (s.map i) (pt.map i)
    ((ns.map i).add l) t) (by unfold T;omega)

private theorem solveGuard (z : Over Γ α S p σ (G.imp H) d)
    (sm : depth (G.imp H) ≤ 1000) (guard : Guard G)
    (s : State Γ α D S) (ns : Names Γ S σ)
    (vp : Pf Γ (Force.valid (targetSite α) p) 512)
    (nx : Pf Γ (named (targetSite α) x) 512)
    (g : Pf Γ (tr (targetSite α) p (Fin.cases x σ) G) (2*T))
    (no : Pf Γ (tr (targetSite α) p (Fin.cases x σ) (N H)) 512) :
    Pf Γ .bot (max d (80*T)+3*T+70000) := by
  refine pad (guard (k:=max d (80*T)+60000) (by omega) s ns vp nx g ?_) (by omega)
  intro m Δ f i q y vq qp ny eq
  have h : Over Δ (f ∘ α) (f S) q (f ∘ σ) (G.imp H) (max d T+10000) := z.lower sm s.toState (pad vp (by decide)) i vq qp
  have l : Pf Δ (tr (targetSite (f ∘ α)) q (Fin.cases y (f ∘ σ)) (G.imp H))
      (max d T+10000) :=
    h (Force.sameContext Δ) y ny
  have t := changed (s.map i).toState (ns.map i) vq (carry i nx) ny eq sm l
  have x' := carryTr i g
  have no' := carryTr i no
  rw [insertMap] at x' no'
  have arg := Force.down (s.map i).last.order (a:=G) (by rw [depth] at sm; unfold Force.B; omega)
    (pad (carryValid i vp) (by decide)) (pad vq (by decide)) qp x'
  have self := Force.self (s.map i).last.order (pad vq (by decide))
  rw [depth] at sm
  have y' := Force.mp (a:=G) (b:=H) (e:=3*T) (by rw [depth]; unfold Force.B; omega)
    t (pad vq (by decide)) (pad self (by decide)) (pad arg (by unfold T;omega))
  exact pad (contradict (by omega) vq qp no' y') (by unfold T; omega)

theorem overImp (z : Over Γ α S p σ (G.imp H) d)
    (sm : depth (G.imp H) ≤ 1000) (guard : Guard G)
    (s : State Γ α D S) (ns : Names Γ S σ)
    (vp : Pf Γ (Force.valid (targetSite α) p) T) :
    Pf Γ (tr (targetSite α) p σ (.all (G.imp H))) (max d (80*T)+3*T+175000) := by
  have a : depth G ≤ 1000 := by rw [depth] at sm; omega
  have b : depth H ≤ 1000 := by rw [depth] at sm; omega
  refine pad (forallI (d:=max d (80*T)+3*T+174000)
    (by rw [depth]; unfold Force.B;omega) ?_) (by omega)
  intro m Δ f i x nx
  refine pad (belowI (d:=max d (80*T)+3*T+173000) (sm.trans (by decide)) ?_) (by omega)
  intro k Ξ g j q vq qp arg
  have c := comp i j
  have t : Over Ξ (g ∘ f ∘ α) (g (f S)) q ((g ∘ f) ∘ σ) (G.imp H) (max d T+10000) :=
    z.lower sm s.toState vp c vq (pad qp (by decide))
  rw [insertMap] at arg ⊢
  refine pad (smallStable (s.map c).last.order vq b
    (belowI (d:=max d (80*T)+3*T+91000) (by simp only [depth,Force.B]; omega) ?_))
    (by unfold T; omega)
  intro l Θ h o u vu uq no
  have t' : Over Θ (h ∘ g ∘ f ∘ α) (h (g (f S))) u (h ∘ (g ∘ f) ∘ σ)
      (G.imp H) (max (max d T+10000) T+10000) :=
    t.lower sm (s.map c).toState (pad vq (by decide)) o vu (pad uq (by decide))
  have z' := Force.down (s.map (comp c o)).last.order (a.trans (by decide))
    (pad (carryValid o vq) (by decide)) (pad vu (by decide))
    (pad uq (by decide)) (carryTr o arg)
  rw [insertMap] at z' no
  rw [Union.botAt]
  exact pad (solveGuard t' sm guard (s.map (comp c o)) (ns.map (comp c o)) vu
    (carry (comp j o) nx) (pad z' (by unfold T;omega)) no) (by unfold T;omega)

theorem upGuard (guard : Guard G) (a : Down G d) (b : Up H h)
    (sm : depth (.all (G.imp H)) ≤ 1000) :
    Up (.all (G.imp H)) (max (max d h) (80*T)+3*T+176000) := by
  intro n Γ α D S p c σ s pt ns yes
  have q : depth (G.imp H) ≤ 1000 := by rw [depth] at sm; omega
  exact pad (overImp (overAll (upImp a b q) sm s pt ns yes)
    q guard s ns pt.live) (by unfold T;omega)

theorem downEx (guard : Guard G) (a : Down G d) (sm : depth (ex G) ≤ 1000) :
    Down (ex G) (max d (80*T)+3*T+260000) := by
  intro n Γ α D S p c σ s pt ns yes
  have q : depth (N (.all (N G))) ≤ 1000 := sm
  simp only [depth] at q
  exact pad (downNot (upGuard guard a upBot (by simp only [depth]; omega))
    sm s pt ns yes) (by unfold T;omega)

end High
end Cross

end Q5Bounds.Frontend.SetProof.Search.Reflection.Operation.Forward.Joint.Lookup.Listing.Collection
end
