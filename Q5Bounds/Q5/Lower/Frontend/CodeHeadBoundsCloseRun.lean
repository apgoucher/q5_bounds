import Q5Bounds.Q5.Lower.Frontend.CodeHeadBoundsClose

/-! # Running the choice argument from local totality

All ground bounds and the transition table are constructed internally.
The final callback receives the one fixed solution along with its table. -/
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

open Atoms.Equation (Unions)
open Hierarchy.FirstHead (powerLaw)
open DecoderArithmetic.Values (closedMap)
open Source.Forcing.Realize (allForceDC)
open Q5Bounds.Choice (dcFormula)

/-- A single condition forcing dependent choice at the required length
suffices. This applies in particular to proper initial segments of a
history in the exclusion argument. -/
theorem LocalMoves.runTight {k : Nat} (moves : LocalMoves Γ w p κ Y U B T t d)
    {rules : List GroundRules.Rule} (ready : GroundRules.Ready Γ rules)
    (paid : Normal.rows.rule ∈ rules) (trPaid : test.rule ∈ rules)
    (E : Order.EqEnv Γ) (O : Force.Preorder Γ w) (A : Foundation.Data Γ w)
    (pair : Order.pairLaw n ∈ Γ) (un : Unions Γ) (pwr : Order.closed n powerLaw ∈ Γ)
    (zero : Pf Γ (ex (empty 0)) 512) (checks : Checks Γ)
    (uniq : Decide.CheckUnique.Small Γ) (vp : Pf Γ (Force.valid w p) 512)
    (ord : Pf Γ (ordinalFormula I) 24)
    (cj : Pf Γ (checkAt κ I) 512) (cy : Pf Γ (checkAt Y X) 512)
    (dc : Pf Γ (dcAt w.carrier w.order p κ) h)
    (first : Pf Γ (memAt w p t Y) e)
    (go : ∀ {m} {Δ : List (HF.Formula m)} {f : Fin n → Fin m}, Force.extend f Γ Δ →
      ∀ q bound R y, Pf Δ (Force.valid (w.map f) q) 0 → Pf Δ (edge (w.map f) q (f p)) 0 →
        Table Δ test (params (w.map f) (f κ) (f Y) (f U) (f B) (f T) (f t)) bound R →
        Pf Δ (Run (w.map f) q (f κ) (f Y) R y) 0 → Pf Δ .bot k) :
    Pf Γ .bot (max (max h e) (max (max d historyCost) k) + 5990) := by
  let l := max (max h e) (max (max d historyCost) k)
  refine pad (Normal.withBounds (d:=l+5380) w I X E pair un pwr checks ?_) (by unfold l historyCost; omega)
  intro m Δ f j Z V H L bounds
  refine pad (withGround (d:=l+4390) (w.map f) L (f Y) (E.map j)
    (carryPair j pair) (un.map j) (closedMap j pwr) (carry j zero) ?_) (by unfold l historyCost; omega)
  intro r Ξ g b J u
  have jb := comp j b
  have dc' := carryAt (a:=dcFormula) (σ:=fun _ => κ) jb dc
  have init := start (A.map jb) (O.map jb) (carryValid jb vp) (carryMem jb first) (g (f κ))
  refine pad (withSequence (P:=test) (κ:=g (f κ)) (l:=max d historyCost) (l':=k)
    (ready.map jb) trPaid (params (w.map (g ∘ f)) (g (f κ)) (g (f Y)) (g (f U))
      (g (f B)) (g (f T)) (g (f t))) J (g (f Y)) (A.map jb) (O.map jb) (carryValid jb vp)
    dc' init ?_ ?_) (by unfold l historyCost; omega)
  · intro o Θ α r R table
    rw [paramsMap] at table
    have jbr := comp jb r
    have ord' := carry jbr ord
    rw [Order.Compose.renOrd] at ord'
    have valid := carryValid jbr vp
    have checkedIndex := carryCheck jbr cj
    have checkedSet := carryCheck jbr cy
    intro m' Δ' f' j'
    exact (u.map r).stepsAt (cost:=historyCost) le_rfl table (bounds.map (comp b r)) (ready.map jbr) paid
      (E.map jbr) (O.map jbr) (A.map jbr) (carryPair jbr pair) (carry jbr zero)
      (uniq.map jbr) valid ord' checkedIndex checkedSet
      (moves.map jbr) j'
  · intro o Θ α r q R y vq qp table run
    rw [paramsMap] at table
    exact go (comp jb r) q (α J) R y vq qp table run

theorem LocalMoves.runAt {k : Nat} (moves : LocalMoves Γ w p κ Y U B T t d)
    {rules : List GroundRules.Rule} (ready : GroundRules.Ready Γ rules)
    (paid : Normal.rows.rule ∈ rules) (trPaid : test.rule ∈ rules)
    (E : Order.EqEnv Γ) (O : Force.Preorder Γ w) (A : Foundation.Data Γ w)
    (pair : Order.pairLaw n ∈ Γ) (un : Unions Γ) (pwr : Order.closed n powerLaw ∈ Γ)
    (zero : Pf Γ (ex (empty 0)) 512) (checks : Checks Γ)
    (uniq : Decide.CheckUnique.Small Γ) (vp : Pf Γ (Force.valid w p) 512)
    (ord : Pf Γ (ordinalFormula I) 24)
    (cj : Pf Γ (checkAt κ I) 512) (cy : Pf Γ (checkAt Y X) 512)
    (dc : Pf Γ (dcAt w.carrier w.order p κ) h)
    (first : Pf Γ (memAt w p t Y) e)
    (go : ∀ {m} {Δ : List (HF.Formula m)} {f : Fin n → Fin m}, Force.extend f Γ Δ →
      ∀ q bound R y, Pf Δ (Force.valid (w.map f) q) 0 → Pf Δ (edge (w.map f) q (f p)) 0 →
        Table Δ test (params (w.map f) (f κ) (f Y) (f U) (f B) (f T) (f t)) bound R →
        Pf Δ (Run (w.map f) q (f κ) (f Y) R y) 0 → Pf Δ .bot k) :
    Pf Γ .bot (max (max h e) (max (max d (2^250)) k) + 5990) := by
  exact pad (moves.runTight ready paid trPaid E O A pair un pwr zero checks
    uniq vp ord cj cy dc first go) (by unfold historyCost; omega)

theorem LocalMoves.run {k : Nat} (moves : LocalMoves Γ w p κ Y U B T t d)
    {rules : List GroundRules.Rule} (ready : GroundRules.Ready Γ rules)
    (paid : Normal.rows.rule ∈ rules) (trPaid : test.rule ∈ rules)
    (E : Order.EqEnv Γ) (O : Force.Preorder Γ w) (A : Foundation.Data Γ w)
    (pair : Order.pairLaw n ∈ Γ) (un : Unions Γ) (pwr : Order.closed n powerLaw ∈ Γ)
    (zero : Pf Γ (ex (empty 0)) 512) (checks : Checks Γ)
    (uniq : Decide.CheckUnique.Small Γ) (vp : Pf Γ (Force.valid w p) 512)
    (ord : Pf Γ (ordinalFormula I) 24)
    (cj : Pf Γ (checkAt κ I) 512) (cy : Pf Γ (checkAt Y X) 512)
    (dc : Pf Γ (rename (three w.carrier w.order κ) allForceDC) h)
    (first : Pf Γ (memAt w p t Y) e)
    (go : ∀ {m} {Δ : List (HF.Formula m)} {f : Fin n → Fin m}, Force.extend f Γ Δ →
      ∀ q bound R y, Pf Δ (Force.valid (w.map f) q) 0 → Pf Δ (edge (w.map f) q (f p)) 0 →
        Table Δ test (params (w.map f) (f κ) (f Y) (f U) (f B) (f T) (f t)) bound R →
        Pf Δ (Run (w.map f) q (f κ) (f Y) R y) 0 → Pf Δ .bot k) :
    Pf Γ .bot (max (max h e) (max (max d (2^250)) k) + 6000) := by
  have atP := atHead (κ:=κ) dc vp
  exact pad (LocalMoves.runAt moves ready paid trPaid E O A pair un pwr zero checks
    uniq vp ord cj cy atP first go) (by omega)

end Dependent.Transition
end Q5Bounds.Frontend.SetProof.HeadForcing
end

