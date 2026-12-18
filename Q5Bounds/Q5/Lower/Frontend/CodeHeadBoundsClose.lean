import Q5Bounds.Q5.Lower.Frontend.CodeHeadBoundsCloseProposal
import Q5Bounds.Q5.Lower.Frontend.CodeHeadBoundsCloseValue

/-! # Closing the transition table under arbitrary histories

The chosen representative lies in the precomputed ground bound. Only
the construction of the row needs the representative. The move and the
returned relation entry both use the caller's actual history. -/
set_option pp.maxSteps 2500
noncomputable section
namespace Q5Bounds.Frontend.SetProof.HeadForcing
open Q5Bounds.Q5.Lower
open LaverWA0 VonNeumannArithmetic
open CodeInduction CodeInduction.ForcedFinish
open SetArithmetic (rename two three)
open GraphKit (depth)
open Force (Pf K Site get pad ap carry comp checkAt edge carryEdge carryValid)
open Atoms.EqLogic (eqAt memAt carryEq carryActive)
open Foundation (carryMem)
open GraphCollect.Assemble.Gap.Early.Index.DC.First
open Q5Bounds.Theory (ordinalFormula)
open Q5Bounds.Choice (seqFormula)
open Decide (carryCheck)
open Decide.Graph (carryPair)
open Search.Reflection.Operation.Forward.Joint.Lookup.Listing.BoundedName (Table)
open private lower from Q5Bounds.Q5.Lower.Frontend.CodeSiteRankDown
namespace Dependent.Transition
variable {n m d h e : Nat} {Γ : List (HF.Formula n)} {Δ : List (HF.Formula m)}
  {w : Site n} {f : Fin n → Fin m}
  {p q z s i κ I X Y R B V H L U J T t b y a : Fin n}

attribute [local irreducible] Q5Bounds.Choice.SetForcing.Atomic.translate

/-- Reserve for a normalized history, its two transports and the
call to the supplied rule. This is strictly below 2^248 + 2^246. -/
abbrev historyCost := 2^248 + 2^245 + 2^244 + 65536

private theorem Ground.respondAt {cost kk : Nat}
    (size : 2^248 + 24000 ≤ cost) (room : kk + 2^244 + 24000 ≤ cost) (u : Ground Γ w L X J)
    (table : Table Γ test (params w κ X U B T t) J R)
    (A : Foundation.Data Γ w) (O : Force.Preorder Γ w) (E : Order.EqEnv Γ)
    (pair : Order.pairLaw n ∈ Γ) (vp : Pf Γ (Force.valid w p) 512)
    (mem : Pf Γ (.mem a L) 513) (eq : Pf Γ (eqAt w p s a) kk)
    (idx : Pf Γ (memAt w p i κ) (2^245))
    (law : Pf Γ (offer w p i s κ X U B T t) d)
    (go : ∀ {m} {Δ : List (HF.Formula m)} {f : Fin n → Fin m}, Force.extend f Γ Δ →
      ∀ q z, Pf Δ (Force.valid (w.map f) q) 512 → Pf Δ (edge (w.map f) q (f p)) (2^239) →
        Pf Δ (memAt (w.map f) q z (f X)) cost →
        Pf Δ (Link (w.map f) q (f R) (f s) z) cost →
        Pf Δ .bot e) : Pf Γ .bot (max (max d e) cost + 200) := by
  refine pad (openOffer (e:=max e cost+160) O vp law ?_) (by omega)
  intro m Δ f j q y vq qp mv
  have v := pad vq (by decide : 0 ≤ 512)
  refine pad (withActive (e:=e) (A.map j) (O.map j) v mv ?_) (by omega)
  intro l Ξ g k r z vr rq act changedMove
  have jk := comp j k
  have vg := carryValid jk vp
  have qg := carryValid k v
  have qpg := carryEdge k qp
  have rp := chainJoin (O.map jk) vg qg vr rq qpg
  have ag := A.map jk
  have idx' := lower ag vg vr rp (carryMem jk idx)
  have eq' := ag.lowerEq vg vr rp (carryEq jk eq)
  have link := (u.map jk).transport (mapTable table jk) ag (O.map jk) (E.map jk)
    (carryPair jk pair) vr (carry jk mem) act idx' changedMove eq'
  refine go jk r z vr (pad rp (by decide))
    (pad (Decide.childMember ag vr act) (le_trans (by decide) size)) (pad link ?_)
  let cap := max (2^248) (kk + 2^244 + 10)
  have final : cap + 20000 ≤ cost := by
    unfold cap
    rcases le_total (2^248) (kk + 2^244 + 10) with a|a
    · rw [max_eq_right a]
      rw [Nat.add_assoc]
      exact le_trans (Nat.add_le_add_left (by decide) _) room
    · rw [max_eq_left a]
      exact le_trans (by decide) size
  refine le_trans (Nat.add_le_add_right ?_ 20000) final
  have base : 2^248 ≤ cap := le_max_left _ _
  refine max_le (le_trans (by decide) base) (max_le (le_trans (by decide) base)
    (max_le ?_ base))
  let j₀ := max (max 512 0) (2^238) + 6
  have small : j₀ ≤ Force.T := by decide
  rcases le_total kk Force.T with a|a
  · have lo : max j₀ kk ≤ Force.T := max_le small a
    rw [max_eq_left lo]
    exact le_trans (by decide) base
  · rw [max_eq_right (le_trans small a),max_eq_right a]
    rw [Nat.add_assoc kk, Nat.add_assoc kk, Nat.add_comm 4]
    have small' : Force.T + 4 + 1 ≤ 2^244 + 10 := by decide
    unfold cap
    rw [Nat.add_assoc kk (2^244) 10]
    exact le_trans (Nat.add_le_add_left small' kk) (le_max_right _ _)

theorem Ground.respond (u : Ground Γ w L X J)
    (table : Table Γ test (params w κ X U B T t) J R)
    (A : Foundation.Data Γ w) (O : Force.Preorder Γ w) (E : Order.EqEnv Γ)
    (pair : Order.pairLaw n ∈ Γ) (vp : Pf Γ (Force.valid w p) 512)
    (mem : Pf Γ (.mem a L) 513) (eq : Pf Γ (eqAt w p s a) (2^249+27))
    (idx : Pf Γ (memAt w p i κ) (2^245))
    (law : Pf Γ (offer w p i s κ X U B T t) d)
    (go : ∀ {m} {Δ : List (HF.Formula m)} {f : Fin n → Fin m}, Force.extend f Γ Δ →
      ∀ q z, Pf Δ (Force.valid (w.map f) q) 512 → Pf Δ (edge (w.map f) q (f p)) (2^239) →
        Pf Δ (memAt (w.map f) q z (f X)) (2^250) →
        Pf Δ (Link (w.map f) q (f R) (f s) z) (2^250) →
        Pf Δ .bot e) : Pf Γ .bot (max (max d e) (2^250) + 200) := by
  exact u.respondAt (by decide) (by decide) table A O E pair vp mem eq idx law go

theorem Ground.stepsAt {cost : Nat} (room : historyCost ≤ cost) {Z : Fin n} (u : Ground Γ w L Y J)
    (table : Table Γ test (params w κ Y U B T t) J R)
    (h : Normal.Bounds Γ w I X Z V H L)
    {rules : List GroundRules.Rule} (ready : GroundRules.Ready Γ rules)
    (paid : Normal.rows.rule ∈ rules)
    (E : Order.EqEnv Γ) (O : Force.Preorder Γ w) (A : Foundation.Data Γ w)
    (pair : Order.pairLaw n ∈ Γ) (zero : Pf Γ (ex (empty 0)) 512)
    (uniq : Decide.CheckUnique.Small Γ) (vp : Pf Γ (Force.valid w p) 512)
    (ord : Pf Γ (ordinalFormula I) 24)
    (cj : Pf Γ (checkAt κ I) 512) (cy : Pf Γ (checkAt Y X) 512)
    (moves : LocalMoves Γ w p κ Y U B T t d) :
    Steps Γ w p κ Y R (max d cost) := by
  have size : 2^248 + 24000 ≤ cost := le_trans (by decide) room
  apply Steps.ofLocal A O vp
  intro m Δ f j i s v vv vp' idx hist go
  have vv' := pad vv (by decide : 0 ≤ 512)
  have ord' := carry j ord
  rw [Order.Compose.renOrd] at ord'
  refine pad ((h.map j).normalizeHistoryTight (e:=max d cost+3000) (ready.map j) paid
    (E.map j) (O.map j) (A.map j) (carryPair j pair) (carry j zero) (uniq.map j)
    vv' ord' (carryCheck j cj) (carryCheck j cy) idx hist ?_) (by omega)
  intro l Ξ g k z _ mem eq
  have jk := comp j k
  have seq := carryAt (σ:=three s i (f Y)) (a:=seqFormula (0:Fin 3) 1 2) k hist
  rw [SetArithmetic.three_map] at seq
  have hit := carryMem k idx
  have offered := moves jk (g i) (g s) (g v) (carryValid k vv) (carryEdge k vp') hit seq
  have up := u.map jk
  have table' := mapTable table jk
  have valid := carryValid k vv'
  have ans := up.respondAt (s:=g s) (i:=g i) (a:=z) (p:=g v)
    (e:=max (max d cost) (2^245)+2048)
    size (le_trans (by decide) room) table' (A.map jk) (O.map jk) (E.map jk) (carryPair jk pair)
    valid mem eq hit offered
  refine pad (ans ?_) (by omega)
  intro o Θ α b q y vq qv member link
  exact go (comp k b) q y vq qv (pad member (by omega)) (pad link (by omega))

theorem Ground.steps {Z : Fin n} (u : Ground Γ w L Y J)
    (table : Table Γ test (params w κ Y U B T t) J R)
    (h : Normal.Bounds Γ w I X Z V H L)
    {rules : List GroundRules.Rule} (ready : GroundRules.Ready Γ rules)
    (paid : Normal.rows.rule ∈ rules)
    (E : Order.EqEnv Γ) (O : Force.Preorder Γ w) (A : Foundation.Data Γ w)
    (pair : Order.pairLaw n ∈ Γ) (zero : Pf Γ (ex (empty 0)) 512)
    (uniq : Decide.CheckUnique.Small Γ) (vp : Pf Γ (Force.valid w p) 512)
    (ord : Pf Γ (ordinalFormula I) 24)
    (cj : Pf Γ (checkAt κ I) 512) (cy : Pf Γ (checkAt Y X) 512)
    (moves : LocalMoves Γ w p κ Y U B T t d) :
    Steps Γ w p κ Y R (max d (2^250)) := by
  exact u.stepsAt (by decide) table h ready paid E O A pair zero uniq vp ord cj cy moves

end Dependent.Transition
end Q5Bounds.Frontend.SetProof.HeadForcing
end

