import Q5Bounds.Q5.Lower.Frontend.CodeSiteMeasureReturnHigh

/-! # Closure of the old names under subsets at the upper limit -/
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

namespace High

/-- The actual power-name lies in the old domain. The upper construction
gives its action on arbitrary names, including names outside the domain. -/
theorem withPower (s : State Γ α D S) (hx : Pf Γ (.mem x S) T)
    (go : ∀ {m} {Δ : List (HF.Formula m)} {f : Fin n → Fin m}, Force.extend f Γ Δ →
      ∀ z, Pf Δ (.mem z (f S)) T → Power.Rows Δ (targetSite (f ∘ α)) (f x) z →
      Pf Δ .bot k) : Pf Γ .bot (max k (6*T)+2^123) := by
  obtain ⟨ps,W,M,L,H,e,u,run,a⟩ := s.high
  let P := HF.Formula.mem x L
  let Q := named (targetSite α) x
  let Ξ := Q :: P :: Γ
  have i : Force.extend id Γ Ξ :=
    Atoms.EqLogic.keep fun _ h => .tail _ (.tail _ h)
  have h : Inside Ξ (targetSite α) L x (2^243) :=
    ⟨get (.tail _ List.mem_cons_self),get List.mem_cons_self⟩
  have b : Pf Ξ .bot (max k (3*T)+2^122) := by
    refine pad (Upper.allocate (d:=max k (3*T)+20) (comp e i) (Upper.move u i)
      Funded.powerPaid Funded.recodePaid run h ?_) (by unfold T; omega)
    intro m Δ f j J z l _ rows
    let R := HF.Formula.mem z (f S)
    have o := Force.addContext Δ R
    have t := go (comp (comp i j) o) z (get List.mem_cons_self) (rows.map o)
    exact (((a.map (comp i j)).old l).cut t).enlarge (of_decide_eq_true rfl)
      (by unfold T; omega)
  apply ((Cross.inside a hx).cut ((Order.extra P (s.live hx)).cut b)).enlarge
  · simp only [price,depth,K,Force.named]
    omega
  unfold T
  omega

private theorem guardSubsetOf (l : Fin r)
    (read : ∀ {n} {Γ : List (HF.Formula n)} {w : Site n} {p : Fin n} {τ : Fin (r+1) → Fin n},
      Force.Laws Γ w → Pf Γ (Force.valid w p) 512 → Pf Γ (tr w p τ G) (2*T) →
      Pf Γ (tr w p τ (Superhuge.subset 0 l.succ)) (3*T)) : Guard G := by
  intro n Γ α D S p x σ k hk s ns v nx arg go
  have yes := read s.last.order v arg
  rw [show Superhuge.subset (0 : Fin (r+1)) l.succ =
      rename (two 0 l.succ) Power.query from rfl, Force.trRename,SetArithmetic.two_map] at yes
  refine pad (withPower (k:=k+400) s (ns l) ?_) (by unfold T at *;omega)
  intro m Δ f i z nz rows
  have s' := s.map i
  have v' := carryValid i v
  let P := tr (targetSite (f ∘ α)) (f p) (two (f x) (f (σ l))) Power.query
  have o := Force.addContext Δ P
  have h : Pf Δ P (3*T) := by
    have a := carryTr i yes
    rw [SetArithmetic.two_map] at a
    exact a
  have l' := s'.toState.last
  have refl := ap (l'.here.refl (f p) (f (σ l))) v'
  have mem := Power.backward (y:=f x) (x:=f (σ l)) (l'.map o) (rows.map o)
    (Order.extra P v') (Order.extra P (carry i nx))
    (pad (Order.extra P refl) (by decide)) (get List.mem_cons_self)
  have self := Force.self l'.order (pad v' (by decide))
  refine pad (Foundation.witness (k:=k+10) (mem.inlineProof h) (pad v' (by decide))
    self ?_) (by unfold T at *;omega)
  intro r Ξ g j q y vq qp act eq
  have child := (s'.toState.map j).child (p:=q) (y:=y) (carry j nz) act
  let Q := HF.Formula.mem y (g (f S))
  have o' := Force.addContext Ξ Q
  have bad := go (comp (comp i j) o') q y (Order.extra Q vq)
    (pad (Order.extra Q qp) (by decide)) (get List.mem_cons_self) (Order.extra Q eq)
  exact (child.cut bad).enlarge (of_decide_eq_true rfl) (by unfold T at *;omega)

theorem guardSubset (l : Fin r) : Guard (Superhuge.subset 0 l.succ) :=
  guardSubsetOf l fun _ _ yes => pad yes (by decide)

/-- A subset test still bounds the new variable when the guard also
requires a specified order type. -/
theorem guardSubsetAnd (l : Fin r) (small : depth G ≤ 1000) :
    Guard (andF (Superhuge.subset 0 l.succ) G) :=
  guardSubsetOf l fun laws v yes =>
    pad (firstAt laws v (of_decide_eq_true rfl) small yes) (by decide)

end High
end Cross

end Q5Bounds.Frontend.SetProof.Search.Reflection.Operation.Forward.Joint.Lookup.Listing.Collection
end
