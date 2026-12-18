import Q5Bounds.Q5.Lower.Frontend.CodeSiteMeasureGraphOrderPath

/-! # Vacuous truth away from old graph arguments -/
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

/-- A formula which holds vacuously if the designated slot has no old
representative. The slot l contains an old graph. -/
def Supported (A : HF.Formula r) (i l : Fin r) (d : Nat) : Prop :=
  ∀ {n} {Γ : List (HF.Formula n)} {α : Fin 19 → Fin n} {D S p : Fin n}
    {σ : Fin r → Fin n} {k : Nat}, State Γ α D S →
    Pf Γ (Force.valid (targetSite α) p) 512 →
    Pf Γ (named (targetSite α) (σ i)) 512 → Pf Γ (.mem (σ l) S) T →
    Seeking Γ α S p (σ i) k → Pf Γ (tr (targetSite α) p σ A) (max k (32*T)+d)

theorem supportedEntry {z : Fin r} (l : Fin r) (e : z = i ∨ z = j)
    (sm : depth B ≤ 1000) : Supported ((entry l i j).imp B) z l 900 := by
  intro n Γ α D S p σ k s v nx ny seek
  have se : depth (entry l i j) ≤ 100 := of_decide_eq_true rfl
  refine pad (belowI (d:=max k (32*T)+880)
    (by rw [depth]; unfold Force.B;omega) ?_) (by omega)
  intro m Δ f o q vq qp yes
  have t := s.map o
  have bad := throughEntry (σ:=f ∘ σ) (l:=l) e t vq (carry o nx) (carry o ny) yes
    (Seeking.lower (seek.map o) t (carryValid o v) vq qp)
  let P := tr ((targetSite α).map f) q (f ∘ σ) B
  apply (Order.extra (P.imp .bot) bad).impI.classical.enlarge _ (by unfold T; omega)
  have sp : depth P ≤ 86+4*depth B := by unfold P tr; exact Line.Ground.depth_bound ..
  simp only [K,price,depth]
  omega

theorem Supported.imp (b : Supported B i l d) (sm : depth (A.imp B) ≤ 1000) :
    Supported (A.imp B) i l (d+20) := by
  intro n Γ α D S p σ k s v nx ny seek
  refine pad (belowI (d:=max k (32*T)+d+5) (sm.trans (by decide)) ?_) (by omega)
  intro m Δ f o q vq qp _
  have t := s.map o
  exact pad (b (σ:=f ∘ σ) t vq (carry o nx) (carry o ny)
    (Seeking.lower (seek.map o) t (carryValid o v) vq qp)) (by unfold T; omega)

theorem Supported.all (g : Supported G i.succ l.succ d) (sm : depth (.all G) ≤ 1000) :
    Supported (.all G) i l (d+6) := by
  intro n Γ α D S p σ k s v nx ny seek
  refine forallI (d:=max k (32*T)+d) (sm.trans (by decide)) ?_
  intro m Δ f o y _
  exact g (σ:=Fin.cases (motive:=fun _ => Fin m) y (f ∘ σ)) (s.map o)
    (carryValid o v) (carry o nx) (carry o ny) (seek.map o)

private theorem solveSupported (l : Fin r) (g : Supported G 0 l.succ d)
    (z : Over Γ α S p σ G h) (sm : depth G ≤ 1000)
    (s : State Γ α D S) (ns : Names Γ S σ)
    (vp : Pf Γ (Force.valid (targetSite α) p) 512)
    (nx : Pf Γ (named (targetSite α) x) 512)
    (no : Pf Γ (tr (targetSite α) p (Fin.cases x σ) (N G)) 512) :
    Pf Γ .bot (max h (32*T)+d+70000) := by
  have seek : Seeking Γ α S p x (max h (32*T)+60000) := by
    intro m Δ f i q y vq qp ny eq
    have data : Over Δ (f ∘ α) (f S) q (f ∘ σ) G (max h T+10000) :=
      z.lower sm s (pad vp (by decide)) i vq (pad qp (by decide))
    have arg : Pf Δ (tr (targetSite (f ∘ α)) q (Fin.cases y (f ∘ σ)) G)
        (max h T+10000) := data (Force.sameContext Δ) y ny
    have t := changed (s.map i) (ns.map i) vq (carry i nx) ny eq sm arg
    have no' := carryTr i no
    rw [insertMap] at no'
    exact pad (contradict sm vq qp no' t) (by unfold T;omega)
  have out := g (σ:=Fin.cases (motive:=fun _=>Fin n) x σ) s vp nx (ns l) seek
  exact pad (contradict sm vp (Force.self s.last.order (pad vp (by decide))) no out)
    (by unfold T;omega)

/-- An arbitrary name can be tested against a law for old arguments. Either
it has a representative covered by the law or its graph premise is false. -/
theorem upSupported (l : Fin r) (g : Supported G 0 l.succ d)
    (a : Up G h) (sm : depth (.all G) ≤ 1000) :
    Up (.all G) (max h (32*T)+d+T+180000) := by
  intro n Γ α D S p c σ s pt ns yes
  have z : Over Γ α S p σ G (max h T+6) := overAll a sm s pt ns yes
  have sz : depth G ≤ 1000 := by rw [depth] at sm;omega
  refine pad (forallI (d:=max h (32*T)+d+T+179000) (sm.trans (by decide)) ?_) (by omega)
  intro m Δ f i x nx
  let P := Force.valid (targetSite (f ∘ α)) (f p)
  have j := Force.addContext Δ P
  have v : Pf (P :: Δ) (Force.valid (targetSite (f ∘ α)) (f p)) 512 :=
    get List.mem_cons_self
  refine pad (Deriv.inlineProof (d:=max h (32*T)+d+178000) ?_ (carry i pt.live))
    (by unfold T; omega)
  refine pad (smallStable (s.map (comp i j)).last.order v sz
    (belowI (d:=max h (32*T)+d+91000) (by simp only [depth,Force.B];omega) ?_))
    (by unfold T;omega)
  intro k Θ f' o q vq qp no
  have io := comp i (comp j o)
  have t : Over Θ (f' ∘ f ∘ α) (f' (f S)) q ((f' ∘ f) ∘ σ) G
      (max (max h T+6) T+10000) :=
    z.lower sz s pt.live io vq (pad qp (by decide))
  rw [Union.botAt]
  rw [insertMap] at no
  exact pad (solveSupported l g t sz (s.map io) (ns.map io) vq
    (carry (comp j o) nx) no) (by unfold T;omega)

end Cross

end Q5Bounds.Frontend.SetProof.Search.Reflection.Operation.Forward.Joint.Lookup.Listing.Collection
end
