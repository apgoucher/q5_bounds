import Q5Bounds.Q5.Lower.Frontend.CodeSiteMeasureReturnRules
import Q5Bounds.Q5.Lower.Frontend.CodeSiteMeasureGraphOrderSupport
import Q5Bounds.Q5.Lower.Frontend.CodeSiteMeasureHugeSubset
import Q5Bounds.Q5.Lower.Frontend.CodeSiteMeasureResidueDomain

/-! Fineness and ultrafilter ascent including the non-leading subset guard. -/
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

open Atoms.EqLogic (memAt eqAt)
open private atomicAt from Q5Bounds.Q5.Lower.Frontend.CodeSiteRankTrans
open private Union.botAt from Q5Bounds.Q5.Lower.Frontend.CodeSiteRankUnionIntro
attribute [local irreducible] memAt eqAt
variable {i j : Fin r} {G H : HF.Formula (r+1)}

theorem supportedMem (i j : Fin r) (sm : depth B ≤ 1000) :
    Supported ((HF.Formula.mem i j).imp B) i j 900 := by
  intro n Γ α D S p σ k s v nx ny seek
  refine pad (belowI (d:=max k (32*T)+880) (by simp only [depth, Force.B]; omega) ?_)
    (by omega)
  intro m Δ f o q vq qp yes
  have t := s.map o
  rw [atomicAt] at yes
  have h : Seeking Δ (f ∘ α) (f S) q (f (σ i)) (max k (2*T)+3) :=
    Seeking.lower (seek.map o) t (carryValid o v) vq qp
  have seekY : Seeking Δ (f ∘ α) (f S) q (f (σ j)) (max (max k (2*T)+3) (20*T)+200) :=
    Seeking.parent h t vq (pad yes (by decide))
  have bad := Seeking.close seekY t vq (carry o ny)
  let P := tr ((targetSite α).map f) q (f ∘ σ) B
  apply (Order.extra (P.imp .bot) bad).impI.classical.enlarge _ (by unfold T; omega)
  have sp : depth P ≤ 86+4*depth B := by unfold P tr; exact Line.Ground.depth_bound ..
  simp only [K,price,depth]
  omega

namespace High

/-- A possibly non-leading guard on the new variable. We keep every
old argument in its domain while exposing the implications preceding it. -/
def Safe (G : HF.Formula (r+1)) (d : Nat) : Prop :=
  ∀ {n} {Γ : List (HF.Formula n)} {α : Fin 19 → Fin n} {D S p x : Fin n}
    {σ : Fin r → Fin n} {k : Nat}, State Γ α D S →
    Pf Γ (Force.valid (targetSite α) p) 512 →
    Pf Γ (named (targetSite α) x) 512 → Names Γ S σ →
    Seeking Γ α S p x k → Pf Γ (tr (targetSite α) p (Fin.cases x σ) G) (max k (80*T)+d)

theorem safeAt (i : Fin r) (h : Supported G 0 i.succ d) : Safe G d := by
  intro n Γ α D S p x σ k s v nx ns seek
  exact pad (h (σ:=Fin.cases (motive:=fun _=>Fin n) x σ)
    s.toState v nx (ns i) seek) (by unfold T;omega)

theorem Safe.imp (b : Safe H d) (sm : depth (G.imp H) ≤ 1000) :
    Safe (G.imp H) (d+20) := by
  intro n Γ α D S p x σ k s v nx ns seek
  refine pad (belowI (d:=max k (80*T)+d+5) (sm.trans (by decide)) ?_) (by omega)
  intro m Δ f o q vq qp _
  have t := s.map o
  rw [insertMap]
  exact pad (b t vq (carry o nx) (ns.map o)
    (Seeking.lower (seek.map o) t.toState (carryValid o v) vq qp)) (by unfold T; omega)

theorem safeGuard (a : Guard G) (sm : depth (G.imp H) ≤ 1000) :
    Safe (G.imp H) (4*T) := by
  intro n Γ α D S p x σ k s v nx ns seek
  refine pad (belowI (d:=max k (80*T)+3*T+20) (sm.trans (by decide)) ?_) (by unfold T;omega)
  intro m Δ f o q vq qp yes
  have t := s.map o
  rw [insertMap] at yes
  have h : Seeking Δ (f ∘ α) (f S) q (f x) (max k (2*T)+3) :=
    Seeking.lower (seek.map o) t.toState (carryValid o v) vq qp
  have bad : Pf Δ .bot (max k (80*T)+10+3*T) := by
    refine a (k:=max k (80*T)+10) (by omega) t (ns.map o) vq (carry o nx)
      (pad yes (by decide)) ?_
    intro l Θ g j b y vb bq ny eq
    let R := edge (targetSite (g ∘ f ∘ α)) b (g q)
    have ext := Force.addContext Θ R
    have z := h (comp j ext) b y (Order.extra R vb) (get List.mem_cons_self)
      (Order.extra R ny) (Order.extra R eq)
    exact (bq.cut z).enlarge (of_decide_eq_true rfl) (by unfold T; omega)
  let P := tr ((targetSite α).map f) q (f ∘ Fin.cases (motive:=fun _ => Fin n) x σ) H
  apply (Order.extra (P.imp .bot) bad).impI.classical.enlarge _ (by unfold T; omega)
  have sp : depth P ≤ 86+4*depth H := by unfold P tr; exact Line.Ground.depth_bound ..
  rw [depth] at sm
  simp only [K,price,depth]
  omega

private theorem solveSafe (g : Safe G d)
    (z : Over Γ α S p σ G h) (sm : depth G ≤ 1000)
    (s : State Γ α D S) (ns : Names Γ S σ)
    (vp : Pf Γ (Force.valid (targetSite α) p) 512)
    (nx : Pf Γ (named (targetSite α) x) 512)
    (no : Pf Γ (tr (targetSite α) p (Fin.cases x σ) (N G)) 512) :
    Pf Γ .bot (max h (80*T)+d+70000) := by
  have seek : Seeking Γ α S p x (max h (80*T)+60000) := by
    intro m Δ f i q y vq qp ny eq
    have data : Over Δ (f ∘ α) (f S) q (f ∘ σ) G (max h T+10000) :=
      z.lower sm s.toState (pad vp (by decide)) i vq (pad qp (by decide))
    have arg : Pf Δ (tr (targetSite (f ∘ α)) q (Fin.cases y (f ∘ σ)) G)
        (max h T+10000) := data (Force.sameContext Δ) y ny
    have t := changed (s.map i).toState (ns.map i) vq (carry i nx) ny eq sm arg
    have no' := carryTr i no
    rw [insertMap] at no'
    exact pad (contradict sm vq qp no' t) (by unfold T;omega)
  have out := g s vp nx ns seek
  exact pad (contradict sm vp (Force.self s.last.order (pad vp (by decide))) no out)
    (by unfold T;omega)

/-- An arbitrary name can be tested against a law for old arguments. Either
it has a representative covered by the law or its guard is false. -/
theorem upSafe (g : Safe G d)
    (a : Up G h) (sm : depth (.all G) ≤ 1000) :
    Up (.all G) (max h (80*T)+d+T+180000) := by
  intro n Γ α D S p c σ s pt ns yes
  have z : Over Γ α S p σ G (max h T+6) := overAll a sm s pt ns yes
  have sz : depth G ≤ 1000 := by rw [depth] at sm;omega
  refine pad (forallI (d:=max h (80*T)+d+T+179000) (sm.trans (by decide)) ?_) (by omega)
  intro m Δ f i x nx
  let P := Force.valid (targetSite (f ∘ α)) (f p)
  have j := Force.addContext Δ P
  have v : Pf (P :: Δ) (Force.valid (targetSite (f ∘ α)) (f p)) 512 :=
    get List.mem_cons_self
  refine pad (Deriv.inlineProof (d:=max h (80*T)+d+178000) ?_ (carry i pt.live))
    (by unfold T; omega)
  refine pad (smallStable (s.map (comp i j)).last.order v sz
    (belowI (d:=max h (80*T)+d+91000) (by simp only [depth,Force.B];omega) ?_))
    (by unfold T;omega)
  intro k Θ f' o q vq qp no
  have io := comp i (comp j o)
  have t : Over Θ (f' ∘ f ∘ α) (f' (f S)) q ((f' ∘ f) ∘ σ) G
      (max (max h T+6) T+10000) :=
    z.lower sz s.toState pt.live io vq (pad qp (by decide))
  rw [Union.botAt]
  rw [insertMap] at no
  exact pad (solveSafe g t sz (s.map io) (ns.map io) vq
    (carry (comp j o) nx) no) (by unfold T;omega)

open Superhuge (subset notF)

private theorem under (i j : Fin r) : Down (subset i j) (12*T) :=
  Down.raise (downAll (downImp (upMem 0 i.succ) (downMem 0 j.succ)
    (of_decide_eq_true rfl)) (of_decide_eq_true rfl)) (by decide)

theorem upFine (i j : Fin r) : Up (Superhuge.fine i j) (210*T) := by
  intro n Γ α D S p c σ s pt ns yes
  exact pad (upGuard (liftGuard (guardMem j)) (downMem 0 j.succ)
    (upEx (upAnd (upMem 0 i.succ.succ)
      (upGuard (liftGuard (guardMem 0)) (downMem 0 1) (upMem 2 0)
        (of_decide_eq_true rfl)) (of_decide_eq_true rfl)) (of_decide_eq_true rfl))
    (of_decide_eq_true rfl) s pt ns yes) (by decide)

private theorem proper (i j : Fin r) :
    Up (.all (.imp (.mem 0 i.succ)
      (andF (subset 0 j.succ) (ex (.mem 0 1))))) (90*T) := by
  intro n Γ α D S p c σ s pt ns yes
  exact pad (upGuard (liftGuard (guardMem i)) (downMem 0 i.succ)
    (upAnd (liftUp (SeedTests.upSubset 0 j.succ))
      (upEx (upMem 0 1) (of_decide_eq_true rfl)) (of_decide_eq_true rfl))
    (of_decide_eq_true rfl) s pt ns yes) (by decide)

/-- The second subset guard is exposed only after the first two implications.
The first variable already has an old representative at this point. -/
private theorem upward (i j : Fin r) :
    Up (.all (.all (.imp (.mem 1 i.succ.succ)
      (.imp (subset 1 0) (.imp (subset 0 j.succ.succ) (.mem 0 i.succ.succ)))))) (95*T) := by
  let B := (subset 0 j.succ.succ).imp (.mem 0 i.succ.succ)
  let C := (subset 1 0).imp B
  let P := (HF.Formula.mem 1 i.succ.succ).imp C
  have g : Safe B (4*T) := safeGuard (guardSubset j.succ) (of_decide_eq_true rfl)
  have h : Safe P (4*T+20+20) :=
    Safe.imp (Safe.imp g (of_decide_eq_true rfl)) (of_decide_eq_true rfl)
  have u : Up P (14*T) := Up.raise (upImp (downMem 1 i.succ.succ)
    (upImp (under 1 0) (upImp (under 0 j.succ.succ) (upMem 0 i.succ.succ)
      (of_decide_eq_true rfl)) (of_decide_eq_true rfl)) (of_decide_eq_true rfl)) (by decide)
  have l : Safe (.all P) 906 :=
    safeAt i (Supported.all (i:=0) (l:=i.succ)
      (supportedMem 1 i.succ.succ (of_decide_eq_true rfl)) (of_decide_eq_true rfl))
  intro n Γ α D S p c σ s pt ns yes
  exact pad (upSafe l (upSafe h u (of_decide_eq_true rfl))
    (of_decide_eq_true rfl) s pt ns yes) (by decide)

private theorem meet (i : Fin r) :
    Up (.all (.all (.imp (.mem 1 i.succ.succ) (.imp (.mem 0 i.succ.succ)
      (ex (andF (.mem 0 i.succ.succ.succ) (andF (subset 0 2) (subset 0 1)))))))) (95*T) := by
  let B := ex (andF (.mem 0 i.succ.succ.succ) (andF (subset 0 2) (subset 0 1)))
  let C := (HF.Formula.mem 0 i.succ.succ).imp B
  let P := (HF.Formula.mem 1 i.succ.succ).imp C
  have u : Up P (39*T) := Up.raise (upImp (downMem 1 i.succ.succ)
    (upImp (downMem 0 i.succ.succ) (upEx (upAnd (upMem 0 i.succ.succ.succ)
      (upAnd (liftUp (SeedTests.upSubset 0 2)) (liftUp (SeedTests.upSubset 0 1))
        (of_decide_eq_true rfl)) (of_decide_eq_true rfl)) (of_decide_eq_true rfl))
      (of_decide_eq_true rfl)) (of_decide_eq_true rfl)) (by decide)
  have h : Safe P 920 := safeAt i.succ
    (Supported.imp (supportedMem 0 i.succ.succ (of_decide_eq_true rfl)) (of_decide_eq_true rfl))
  have l : Safe (.all P) 906 :=
    safeAt i (Supported.all (i:=0) (l:=i.succ)
      (supportedMem 1 i.succ.succ (of_decide_eq_true rfl)) (of_decide_eq_true rfl))
  intro n Γ α D S p c σ s pt ns yes
  exact pad (upSafe l (upSafe h u (of_decide_eq_true rfl))
    (of_decide_eq_true rfl) s pt ns yes) (by decide)

private theorem complement (i j : Fin r) :
    Up (.all (.imp (subset 0 j.succ)
      (orF (.mem 0 i.succ) (ex (andF (.mem 0 i.succ.succ)
        (.all (.imp (.mem 0 1) (notF (.mem 0 2))))))))) (95*T) := by
  intro n Γ α D S p c σ s pt ns yes
  exact pad (upGuard (guardSubset j) (under 0 j.succ)
    (upImp (downNot (upMem 0 i.succ) (of_decide_eq_true rfl))
      (upEx (upAnd (upMem 0 i.succ.succ)
        (upGuard (liftGuard (guardMem 0)) (downMem 0 1)
          (upNot (downMem 0 2) (of_decide_eq_true rfl)) (of_decide_eq_true rfl))
        (of_decide_eq_true rfl)) (of_decide_eq_true rfl)) (of_decide_eq_true rfl))
    (of_decide_eq_true rfl) s pt ns yes) (by decide)

theorem upUltra (i j : Fin r) : Up (Superhuge.ultrafilter i j) (210*T) :=
  Up.raise (upAnd (upMem j i)
    (upAnd (proper i j)
      (upAnd (upward i j)
        (upAnd (meet i) (complement i j) (of_decide_eq_true rfl))
        (of_decide_eq_true rfl)) (of_decide_eq_true rfl)) (of_decide_eq_true rfl)) (by decide)

end High
end Cross

end Q5Bounds.Frontend.SetProof.Search.Reflection.Operation.Forward.Joint.Lookup.Listing.Collection
end
