import Q5Bounds.Q5.Lower.Frontend.CodeSiteRankCollectionFinish

/-! # Representatives along a forced membership path -/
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

/-- The contradictory continuation for a representative below p. -/
def Seeking (Γ : List (HF.Formula n)) (α : Fin 19 → Fin n) (S p x : Fin n) (k : Nat) :=
  ∀ {m} {Δ : List (HF.Formula m)} {f : Fin n → Fin m}, Force.extend f Γ Δ →
    ∀ q y, Pf Δ (Force.valid (targetSite (f ∘ α)) q) 512 →
      Pf Δ (edge (targetSite (f ∘ α)) q (f p)) 512 →
      Pf Δ (.mem y (f S)) T → Pf Δ (eqAt (targetSite (f ∘ α)) q (f x) y) 512 →
      Pf Δ .bot k

theorem Seeking.map (s : Seeking Γ α S p x k) (i : Force.extend f Γ Δ) :
    Seeking Δ (f ∘ α) (f S) (f p) (f x) k :=
  fun j => s (comp i j)

theorem Seeking.lower (s : Seeking Γ α S p x k) (a : State Γ α D S)
    (v : Pf Γ (Force.valid (targetSite α) p) 512)
    (u : Pf Γ (Force.valid (targetSite α) q) 512)
    (l : Pf Γ (edge (targetSite α) q p) 512) :
    Seeking Γ α S q x (max k (2*T)+3) := by
  intro m Δ f i r y vr rq ny eq
  have link := Force.join (a.map i).last.order (pad (carryValid i v) (by decide))
    (pad (carryValid i u) (by decide)) (pad vr (by decide))
    (pad rq (by decide)) (pad (carryEdge i l) (by decide))
  let P := edge (targetSite (f ∘ α)) r (f p)
  have j := Force.addContext Δ P
  have bad := s (comp i j) r y (Order.extra P vr) (get List.mem_cons_self)
    (Order.extra P ny) (Order.extra P eq)
  exact (link.cut bad).enlarge (of_decide_eq_true rfl) (by unfold T; omega)

theorem Seeking.close (s : Seeking Γ α S p x k) (a : State Γ α D S)
    (v : Pf Γ (Force.valid (targetSite α) p) 512) (n : Pf Γ (.mem x S) T) :
    Pf Γ .bot (max k (2*T)+10) := by
  let P := edge (targetSite α) p p
  let Q := eqAt (targetSite α) p x x
  have i := comp (Force.addContext Γ P) (Force.addContext _ Q)
  have bad := s i p x (carryValid i v) (get (.tail _ List.mem_cons_self)) (carry i n)
    (get List.mem_cons_self)
  have refl := ap (a.last.here.refl p x) v
  have z : Pf (P :: Γ) .bot (max k (2*T)+5) := by
    apply ((Order.extra P refl).cut bad).enlarge _ (by unfold T; omega)
    have sz := Atoms.EqLogic.eqDepth (targetSite α) p x x
    simp only [K,price,depth]
    omega
  exact ((Force.self a.last.order (pad v (by decide))).cut z).enlarge
    (of_decide_eq_true rfl) (by unfold T;omega)

private theorem moveMember (a : Foundation.Data Γ w)
    (v : Pf Γ (Force.valid w p) 512) (m : Pf Γ (memAt w p x y) (17*T))
    (yz : Pf Γ (eqAt w p y z) 512) : Pf Γ (memAt w p x z) (20*T) := by
  let P := memAt w p x y
  let Q := eqAt w p x x
  have i := comp (Force.addContext Γ P) (Force.addContext _ Q)
  have out := (a.map i).member (x:=x) (y:=x) (z:=y) (t:=z)
    (carryValid i v) (get List.mem_cons_self) (carryEq i yz) (get (.tail _ List.mem_cons_self))
  have refl := ap (a.here.refl p x) v
  exact pad ((out.inlineProof (Order.extra P refl)).inlineProof m) (by decide)

theorem Seeking.parent (s : Seeking Γ α S p x k) (a : State Γ α D S)
    (v : Pf Γ (Force.valid (targetSite α) p) 512)
    (m : Pf Γ (memAt (targetSite α) p x y) (16*T)) :
    Seeking Γ α S p y (max k (20*T)+200) := by
  intro r Δ f i q z vq qp nz yz
  have t := a.map i
  have l := Force.down (d:=16*T) t.last.order (a:=.mem (0 : Fin 2) 1)
    (σ:=two (f x) (f y)) (by decide) (pad (carryValid i v) (by decide))
    (pad vq (by decide)) (pad qp (by decide)) (by
      rw [atomicAt]
      exact carryMem i m)
  rw [atomicAt] at l
  have hit := moveMember (x:=f x) (y:=f y) (z:=z) t.last vq (pad l (by decide)) yz
  have self := Force.self t.last.order (pad vq (by decide))
  refine pad (Foundation.witness (k:=max k (20*T)+12) hit (pad vq (by decide)) self ?_)
    (by unfold T; omega)
  intro l Θ g j b u vb bq act eq
  have child := (t.map j).child (p:=b) (y:=u) (carry j nz) act
  have seek : Seeking Δ (f ∘ α) (f S) q (f x) (max k (2*T)+3) :=
    Seeking.lower (s.map i) t (carryValid i v) vq qp
  let P := HF.Formula.mem u (g (f S))
  have o := Force.addContext Θ P
  have bad := seek (comp j o) b u (Order.extra P vb) (Order.extra P bq)
    (get List.mem_cons_self) (Order.extra P eq)
  exact (child.cut bad).enlarge (of_decide_eq_true rfl) (by unfold T; omega)

end Cross

end Q5Bounds.Frontend.SetProof.Search.Reflection.Operation.Forward.Joint.Lookup.Listing.Collection
end
