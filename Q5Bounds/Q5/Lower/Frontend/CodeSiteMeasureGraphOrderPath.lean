import Q5Bounds.Q5.Lower.Frontend.CodeSiteMeasureGraphOrderSeek

/-! # Old representatives for both coordinates of a forced entry -/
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

private theorem witnessAt (a : Foundation.Data Γ w) (v : Pf Γ (Force.valid w p) 512)
    (sz : depth (ex G) ≤ 1000) (h : Pf Γ (tr w p σ (ex G)) (2*T))
    (go : ∀ {m} {Δ : List (HF.Formula m)} {f : Fin n → Fin m}, Force.extend f Γ Δ →
      ∀ q y, Pf Δ (Force.valid (w.map f) q) 512 →
        Pf Δ (edge (w.map f) q (f p)) 512 → Pf Δ (named (w.map f) y) 512 →
        Pf Δ (tr (w.map f) q (Fin.cases y (f ∘ σ)) G) 512 → Pf Δ .bot k) :
    Pf Γ .bot (max k (2*T)+30) := by
  have b : depth (N (.all (N G))) ≤ 1000 := sz
  simp only [depth] at b
  have no : Pf Γ (tr w p σ (.all (N G))) (k+16) := by
    refine forallI (d:=k+10) (by simp only [depth,Force.B]; omega) ?_
    intro m Δ f i y ny
    refine belowI (d:=k) (by simp only [depth,Force.B];omega) ?_
    intro l Θ g j q vq qp yes
    rw [insertMap] at yes
    rw [Union.botAt]
    exact go (comp i j) q (g y) vq qp (carry j ny) yes
  have bad := Force.mp (a:=.all (N G)) (b:=.bot) (e:=max k (2*T)+16)
    (sz.trans (by decide)) h (pad v (by unfold T; omega))
    (pad (Force.self a.order (pad v (by decide))) (by unfold T;omega)) (pad no (by omega))
  rw [Union.botAt] at bad
  exact pad bad (by omega)

private theorem lowerMem (a : Foundation.Data Γ w)
    (v : Pf Γ (Force.valid w p) 512) (u : Pf Γ (Force.valid w q) 512)
    (e : Pf Γ (edge w q p) 512) (h : Pf Γ (memAt w p x y) d) :
    Pf Γ (memAt w q x y) (max d T+20) := by
  have src : Pf Γ (tr w p (two x y) (.mem 0 1)) d := by rw [atomicAt]; exact h
  have t := Force.down a.order (by decide) (pad v (by decide)) (pad u (by decide))
    (pad e (by decide)) src
  rw [atomicAt] at t
  exact t

private theorem outerRight {i j l z : Fin r} (e : z = i ∨ z = j)
    (a : Foundation.Data Γ w) (v : Pf Γ (Force.valid w p) 512)
    (nx : Pf Γ (named w (σ z)) 512)
    (yes : Pf Γ (tr w p σ (andF (doubleton i j l) A)) (2*T)) (sm : depth A ≤ 1000) :
    Pf Γ (memAt w p (σ z) (σ l)) (6*T) := by
  let P := tr w p σ (doubleton i j l)
  have o := Force.addContext Γ P
  have h := firstAt a.order v (of_decide_eq_true rfl) sm yes
  have m := pairShows i j l z e (σ:=σ) (a.map o) (Order.extra P v)
    (Order.extra P nx) (get List.mem_cons_self)
  exact pad (m.inlineProof h) (by decide)

private theorem throughPair {z a b : Fin r} (e : z = i ∨ z = j)
    (s : State Γ α D S) (v : Pf Γ (Force.valid (targetSite α) p) 512)
    (nx : Pf Γ (named (targetSite α) (σ z)) 512)
    (nu : Pf Γ (named (targetSite α) (σ b)) 512)
    (m : Pf Γ (memAt (targetSite α) p (σ l) y) (16*T)) (ny : Pf Γ (.mem y S) T)
    (yes : Pf Γ (tr (targetSite α) p σ
      (andF (doubleton i i a) (andF (doubleton i j b) (doubleton a b l)))) 512)
    (seek : Seeking Γ α S p (σ z) k) :
    Pf Γ .bot (max k (20*T)+650) := by
  have u := secondAt s.last.order v (of_decide_eq_true rfl) (of_decide_eq_true rfl) yes
  have t := outerRight (l:=b) (σ:=σ) (A:=doubleton a b l) e s.last v nx (pad u (by decide)) (of_decide_eq_true rfl)
  have hit := ShowsMember.right (A:=doubleton i j b) (pairShows a b l b (.inr rfl))
    (of_decide_eq_true rfl) (σ:=σ) s.last v nu (pad u (by decide))
  have u' : Seeking Γ α S p (σ b) (max k (20*T)+200) :=
    seek.parent s v (pad t (by decide))
  have w' : Seeking Γ α S p (σ l) (max k (20*T)+400) := by
    have z : max (max k (20*T)+200) (20*T)+200 = max k (20*T)+400 := by omega
    rw [← z]
    intro m Δ f o
    exact u'.parent s v (pad hit (by decide)) o
  exact pad (Seeking.close (w'.parent s v m) s v ny) (by unfold T;omega)

private theorem throughOrdered {z : Fin r} (e : z = i ∨ z = j)
    (s : State Γ α D S) (v : Pf Γ (Force.valid (targetSite α) p) 512)
    (nx : Pf Γ (named (targetSite α) (σ z)) 512)
    (m : Pf Γ (memAt (targetSite α) p (σ l) y) (2*T)) (ny : Pf Γ (.mem y S) T)
    (yes : Pf Γ (tr (targetSite α) p σ (VonNeumannArithmetic.ordered i j l)) (2*T))
    (seek : Seeking Γ α S p (σ z) k) :
    Pf Γ .bot (max k (20*T)+750) := by
  unfold VonNeumannArithmetic.ordered at yes
  refine pad (witnessAt (k:=max k (20*T)+710) s.last v (of_decide_eq_true rfl) yes ?_)
    (by unfold T;omega)
  intro m₁ Δ f o q u vq qp _ first
  have d := s.map o
  have w := lowerMem d.last (carryValid o v) vq qp (carryMem o m)
  have z' : Seeking Δ (f ∘ α) (f S) q (f (σ z)) (max k (2*T)+3) :=
    Seeking.lower (seek.map o) d (carryValid o v) vq qp
  refine pad (witnessAt (k:=max k (20*T)+670) d.last vq (of_decide_eq_true rfl)
    (pad first (by decide)) ?_) (by unfold T;omega)
  intro m₂ Θ g h t b vt tq nb pair
  have a := comp o h
  have d' := s.map a
  have w' := lowerMem d'.last (carryValid h vq) vt tq (carryMem h w)
  have es : z.succ.succ = i.succ.succ ∨ z.succ.succ = j.succ.succ :=
    e.imp (congrArg (Fin.succ ∘ Fin.succ)) (congrArg (Fin.succ ∘ Fin.succ))
  let τ : Fin (r+2) → Fin m₂ :=
    Fin.cases b (g ∘ Fin.cases (motive:=fun _ => Fin m₁) u (f ∘ σ))
  exact pad (throughPair (σ:=τ) (a:=1) (b:=0) (l:=l.succ.succ) (y:=g (f y))
    es d' vt (carry a nx) nb (pad w' (by decide)) (carry a ny) pair
    (Seeking.lower (z'.map h) d' (carryValid h vq) vt tq)) (by unfold T;omega)

/-- Either component of a forced entry in an old graph admits an old
representative. The second doubleton of its Kuratowski pair contains
both components, so the same membership path handles both cases. -/
theorem throughEntry {z : Fin r} (e : z = i ∨ z = j)
    (s : State Γ α D S) (v : Pf Γ (Force.valid (targetSite α) p) 512)
    (nx : Pf Γ (named (targetSite α) (σ z)) 512) (ny : Pf Γ (.mem (σ l) S) T)
    (yes : Pf Γ (tr (targetSite α) p σ (entry l i j)) 512)
    (seek : Seeking Γ α S p (σ z) k) : Pf Γ .bot (max k (20*T)+800) := by
  unfold entry at yes
  refine pad (witnessAt (k:=max k (20*T)+760) s.last v (of_decide_eq_true rfl)
    (pad yes (by decide)) ?_) (by unfold T;omega)
  intro m Δ f o q u vq qp _ row
  have d := s.map o
  have left := firstAt d.last.order vq (of_decide_eq_true rfl) (of_decide_eq_true rfl) row
  have right := secondAt d.last.order vq (of_decide_eq_true rfl) (of_decide_eq_true rfl) row
  rw [atomicAt] at right
  have es : z.succ = i.succ ∨ z.succ = j.succ := e.imp (congrArg Fin.succ) (congrArg Fin.succ)
  let τ : Fin (r+1) → Fin m := Fin.cases u (f ∘ σ)
  exact pad (throughOrdered (σ:=τ) (l:=0) (y:=f (σ l)) es d vq (carry o nx)
    (pad right (by decide)) (carry o ny) (pad left (by decide))
    (Seeking.lower (seek.map o) d (carryValid o v) vq qp)) (by unfold T;omega)

end Cross

end Q5Bounds.Frontend.SetProof.Search.Reflection.Operation.Forward.Joint.Lookup.Listing.Collection
end
