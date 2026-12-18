import Q5Bounds.Q5.Lower.Frontend.CodeSiteMeasureHugeCommon
import Q5Bounds.Q5.Lower.Frontend.CodeSiteMeasureGraphOrder
import Q5Bounds.Q5.Lower.Frontend.CodeSitePureLift

/-! # Old representatives for maps with old source and target -/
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

namespace High
open private Force.trRename from Q5Bounds.Q5.Lower.Frontend.CodeSetForceProof
variable {a g v : Fin n}

private theorem shortNames (ns : ∀ i, Pf Γ (named w (σ i)) (5*T))
    (go : ∀ {Δ}, Force.extend id Γ Δ → (∀ i, Pf Δ (named w (σ i)) T) → Pf Δ .bot k) :
    Pf Γ .bot (max k (5*T)+4*r) := by
  induction r generalizing Γ with
  | zero =>
    exact pad (go (Force.sameContext Γ) fun i => i.elim0) (by omega)
  | succ r ih =>
    let P := named w (σ 0)
    have i := Force.addContext Γ P
    have next : Pf (P::Γ) .bot (max k (5*T)+4*r) := by
      refine ih (σ:=σ ∘ Fin.succ) (fun j => carry i (ns j.succ)) ?_
      intro Δ o a
      exact go (comp i o) (Fin.cases (carry o (get List.mem_cons_self)) a)
    exact ((ns 0).cut next).enlarge (of_decide_eq_true rfl) (by omega)

private theorem lawAt (s : State Γ α D S) (v : Pf Γ (Force.valid (targetSite α) p) 512)
    (rows : Power.Rows Γ (targetSite α) x y) (u : Fin n) :
    Pf Γ (tr (targetSite α) p (three y x u) Power.claim) (60*T) := by
  obtain ⟨ps,W,M,L,H,e,un,run,a⟩ := s.high
  have A := s.toState.last
  let P := eqAt (targetSite α) p x x
  have i := Force.addContext Γ P
  have h := Power.law (x:=x) (A.map i) ((Union.preorderAt e).map i) (rows.map i)
    (Order.extra P v) (get List.mem_cons_self) u
  exact pad (h.inlineProof (ap (A.here.refl p x) v)) (by decide)

private def slots (x y z g a b c : Fin n) : Fin 7 → Fin n :=
  Fin.cases x (Fin.cases y (Fin.cases z (Fin.cases g (three a b c))))

private theorem boundMap (s : State Γ α D S) (v : Pf Γ (Force.valid (targetSite α) p) 512)
    (ρ : Fin 7 → Fin n)
    (names : ∀ i, Pf Γ (named (targetSite α) (ρ i)) T)
    (left : Pf Γ (tr (targetSite α) p (two (ρ 0) (ρ 2)) Power.query) (12*T))
    (right : Pf Γ (tr (targetSite α) p (two (ρ 1) (ρ 2)) Power.query) (12*T))
    (fn : Pf Γ (tr (targetSite α) p (three (ρ 3) (ρ 0) (ρ 1))
      (Superhuge.mapOn 0 1 2)) (2*T))
    (a : Power.Rows Γ (targetSite α) (ρ 2) (ρ 4))
    (b : Power.Rows Γ (targetSite α) (ρ 4) (ρ 5))
    (c : Power.Rows Γ (targetSite α) (ρ 5) (ρ 6)) :
    Pf Γ (memAt (targetSite α) p (ρ 3) (ρ 6)) (61*T) := by
  obtain ⟨ps,W,M,L,H,e,un,run,domain⟩ := s.high
  have l := lawAt s v a (ρ 0)
  have m := lawAt s v b (ρ 0)
  have h := lawAt s v c (ρ 0)
  have out : Pf Γ (tr (targetSite α) p ρ (.mem 3 6)) (61*T) := by
    refine Map.boundAt s.toState.last un.closure (pad v (by decide)) names ?_ ?_ ?_ ?_ ?_ ?_
    · change Pf Γ (tr _ _ _ (rename (two 0 2) Power.query)) _
      rw [Force.trRename,SetArithmetic.two_map]
      exact pad left (by decide)
    · change Pf Γ (tr _ _ _ (rename (two 1 2) Power.query)) _
      rw [Force.trRename,SetArithmetic.two_map]
      exact pad right (by decide)
    · change Pf Γ (tr _ _ _ (rename (three 3 0 1) (Superhuge.mapOn 0 1 2))) _
      rw [Force.trRename,SetArithmetic.three_map]
      exact pad fn (by decide)
    · rw [Force.trRename,SetArithmetic.three_map]
      exact l
    · rw [Force.trRename,SetArithmetic.three_map]
      exact m
    · rw [Force.trRename,SetArithmetic.three_map]
      exact h
  rw [atomicAt] at out
  exact out

private theorem useBound (hk : 80*T ≤ k) (s : State Γ α D S) (v : Pf Γ (Force.valid (targetSite α) p) 512)
    (ρ : Fin 7 → Fin n)
    (names : ∀ i, Pf Γ (named (targetSite α) (ρ i)) (5*T))
    (left : Pf Γ (tr (targetSite α) p (two (ρ 0) (ρ 2)) Power.query) (12*T))
    (right : Pf Γ (tr (targetSite α) p (two (ρ 1) (ρ 2)) Power.query) (12*T))
    (fn : Pf Γ (tr (targetSite α) p (three (ρ 3) (ρ 0) (ρ 1))
      (Superhuge.mapOn 0 1 2)) (2*T))
    (a : Power.Rows Γ (targetSite α) (ρ 2) (ρ 4))
    (b : Power.Rows Γ (targetSite α) (ρ 4) (ρ 5))
    (c : Power.Rows Γ (targetSite α) (ρ 5) (ρ 6)) :
    Pf Γ (.mem (ρ 6) S) T → Seeking Γ α S p (ρ 3) k → Pf Γ .bot (k+1000) := by
  intro old seek
  refine pad (shortNames (σ:=ρ) (k:=k+900) names ?_) (by unfold T at *;omega)
  intro Δ i small
  have l : Pf Δ (memAt (targetSite α) p (ρ 3) (ρ 6)) (61*T) :=
    boundMap (s.map i) (carryValid i v) ρ small (carryTr i left) (carryTr i right)
      (carryTr i fn) (a.map i) (b.map i) (c.map i)
  let P := memAt (targetSite α) p (ρ 3) (ρ 6)
  have j := Force.addContext Δ P
  have ij := comp i j
  have data := (s.map ij).toState
  have t := carryValid ij v
  have bad := Seeking.close (Seeking.parent (seek.map ij) data t (get List.mem_cons_self))
    data t (carry ij old)
  apply (l.cut bad).enlarge _ (by unfold T at *;omega)
  have sm : depth (memAt (targetSite α) p (ρ 3) (ρ 6)) ≤ 86 := by
    unfold memAt tr
    exact (Line.Ground.depth_bound (.mem 0 1 : HF.Formula 2) p
      (targetSite α).carrier (targetSite α).order (targetSite α).names (two (ρ 3) (ρ 6))).trans
      (by decide)
  simp only [price,depth,K]
  omega

private theorem throughMap (hk : 80*T ≤ k) (s : State Γ α D S)
    (v : Pf Γ (Force.valid (targetSite α) p) 512)
    (nx : Pf Γ (.mem x S) T) (ny : Pf Γ (.mem y S) T)
    (ng : Pf Γ (named (targetSite α) g) 512)
    (fn : Pf Γ (tr (targetSite α) p (three g x y) (Superhuge.mapOn 0 1 2)) (2*T))
    (seek : Seeking Γ α S p g k) : Pf Γ .bot (k+T) := by
  refine pad (withCommon (k:=k+4*2^123) s nx ny p ?_) (by unfold T at *;omega)
  intro m Δ f i z nz left right
  refine pad (withPower (k:=k+3*2^123) (s.map i) nz ?_) (by unfold T at *;omega)
  intro n₁ Ξ f₁ i₁ z₁ nz₁ pow₁
  have e₁ := comp i i₁
  refine pad (withPower (k:=k+2*2^123) (s.map e₁) nz₁ ?_) (by unfold T at *;omega)
  intro n₂ Λ f₂ i₂ z₂ nz₂ pow₂
  have e₂ := comp e₁ i₂
  refine pad (withPower (k:=k+1000) (s.map e₂) nz₂ ?_) (by unfold T at *;omega)
  intro n₃ Θ f₃ i₃ z₃ nz₃ pow₃
  have e := comp e₂ i₃
  have j := comp i₂ i₃
  have o := comp i₁ j
  let t := f₃ ∘ f₂ ∘ f₁ ∘ f
  let ρ := slots (t x) (t y) (f₃ (f₂ (f₁ z))) (t g) (f₃ (f₂ z₁)) (f₃ z₂) z₃
  have data := s.map e
  have names : ∀ u, Pf Θ (named (targetSite (t ∘ α)) (ρ u)) (5*T) :=
    Fin.cases (data.live (carry e nx)) (Fin.cases (data.live (carry e ny))
      (Fin.cases (data.live (carry o nz)) (Fin.cases (pad (carry e ng) (by decide))
        (Fin.cases (data.live (carry j nz₁)) (Fin.cases (data.live (carry i₃ nz₂))
          (Fin.cases (data.live nz₃) fun i => i.elim0))))))
  have l := carryTr o left
  have r := carryTr o right
  have m := carryTr e fn
  rw [SetArithmetic.two_map] at l r
  rw [SetArithmetic.three_map] at m
  exact useBound hk data (carryValid e v) ρ names l r m (pow₁.map j) (pow₂.map i₃)
    pow₃ nz₃ (seek.map e)

/-- Every graph with old domain and codomain is bounded. Extra conclusions,
including injectivity and order preservation, do not enter this argument. -/
private theorem guardVia (i j : Fin r)
    (getMap : ∀ {n} {Γ : List (HF.Formula n)} {w : Site n} {p : Fin n}
      {ρ : Fin (r+1) → Fin n}, Force.Laws Γ w → Pf Γ (Force.valid w p) 512 →
      Pf Γ (tr w p ρ G) (2*T) → Pf Γ (tr w p ρ (Superhuge.mapOn 0 i.succ j.succ)) (4*T)) :
    Guard G := by
  intro n Γ α D S p x σ k hk s ns v nx yes go
  have f := getMap s.toState.last.order v yes
  rw [show Superhuge.mapOn 0 i.succ j.succ =
    rename (three 0 i.succ j.succ) (Superhuge.mapOn 0 1 2) from rfl,
    Force.trRename,SetArithmetic.three_map] at f
  let P := tr (targetSite α) p (three x (σ i) (σ j)) (Superhuge.mapOn 0 1 2)
  change Pf Γ P (4*T) at f
  have o := Force.addContext Γ P
  have bad : Pf (P::Γ) .bot (k+T) := by
    refine throughMap hk (s.map o) (carryValid o v) (carry o (ns i))
      (carry o (ns j)) (carry o nx) (get List.mem_cons_self) ?_
    intro m Δ g l q z vq qp nz eq
    exact go (comp o l) q z vq (pad qp (by decide)) nz eq
  apply (f.cut bad).enlarge _ (by unfold T at *;omega)
  have t : depth P ≤ 86+4*depth (Superhuge.mapOn (0 : Fin 3) 1 2) := by
    unfold P tr
    exact Line.Ground.depth_bound ..
  have sm : depth (Superhuge.mapOn (0 : Fin 3) 1 2) ≤ 100 := by decide +kernel
  simp only [K,price,depth]
  omega

theorem guardMap (i j : Fin r) : Guard (Superhuge.mapOn 0 i.succ j.succ) :=
  guardVia i j (fun _ _ h => pad h (by decide))

private theorem mapFromBijection
    (a : Force.Laws Γ w) (v : Pf Γ (Force.valid w p) 512)
    (yes : Pf Γ (tr w p σ (Superhuge.bijective l i j)) d) :
    Pf Γ (tr w p σ (Superhuge.mapOn l i j)) (max d T+81000) := by
  have sm := bijectiveSize l i j
  unfold Superhuge.bijective at yes sm
  rw [GraphKit.depth_and] at sm
  exact firstAt a v (by omega) (by omega) yes

theorem guardBijection (i j : Fin r) : Guard (Superhuge.bijective 0 i.succ j.succ) :=
  guardVia i j (fun a v h => pad (mapFromBijection a v h) (by decide))

theorem guardOrder (i j : Fin r) (Q : HF.Formula (r+1)) (sm : depth Q ≤ 500) :
    Guard (andF (Superhuge.bijective 0 i.succ j.succ) Q) := by
  refine guardVia i j ?_
  intro n Γ w p ρ a v h
  have b := firstAt a v ((bijectiveSize 0 i.succ j.succ).trans (by decide))
    (sm.trans (by decide)) h
  exact pad (mapFromBijection a v b) (by decide)

end High
end Cross

end Q5Bounds.Frontend.SetProof.Search.Reflection.Operation.Forward.Joint.Lookup.Listing.Collection
end
