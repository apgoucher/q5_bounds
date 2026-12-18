import Q5Bounds.Q5.Lower.Frontend.CodeHeadBoundsCloseGood
import Q5Bounds.Q5.Lower.Frontend.CodeInitialExclusionPieces

/-! # Running head choice at a proper initial segment of the first failure

The only choice premise is the previous-length conjunct of the
actual local failure. It is used at the projected working condition. -/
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
open Q5Bounds.Choice (dcFormula)
open GraphCollect.Assemble.Gap.Early.Index.DC.Exclusion (Pieces LocalFailure)
variable {W high η r x t₀ T₀ : Fin n}

theorem shortChoice (E : Order.EqEnv Γ) (A : Foundation.Data Γ w)
    (pair : Order.pairLaw n ∈ Γ) (zero : Pf Γ (ex (empty 0)) 512)
    (uniq : Decide.CheckUnique.Small Γ) (vp : Pf Γ (Force.valid w p) 512)
    (fail : LocalFailure Γ W high z t₀ η r x w.carrier w.order T₀)
    (pieces : Pieces Γ q w.carrier w.order r x t₀)
    (pq : Pf Γ (edge w p q) (2^245))
    (ci : Pf Γ (checkAt κ I) 512) (short : Pf Γ (.mem I η) 512) :
    Pf Γ (dcAt w.carrier w.order p κ) (2^245+5) := by
  have c : Pf Γ (checkAt t₀ η) 512 := pad fail.check (by decide)
  have live := Decide.Graph.realiseAt w p E pair zero uniq c short ci
  have hit := Decide.childMember A vp live
  let σ : Fin 4 → Fin n := Fin.cases κ (three r x t₀)
  have index : Pf Γ (tr p w.carrier w.order σ (.mem 0 3)) (2^245) :=
    pad hit (by decide)
  have use := everyAt (φ:=.imp (.mem 0 3) (rename (fun _ => 0) dcFormula))
    (by decide +kernel) pieces.previous κ
  have ans := applyAt (σ:=σ) (a:=.mem (0:Fin 4) 3) (b:=rename (fun _ => 0) dcFormula)
    (by decide +kernel) use vp pq index
  rw [reindex] at ans
  exact pad ans (by decide)

theorem GoodMoves.shortRun {k : Nat} (moves : GoodMoves Γ w p κ Y U B T t d)
    {rules : List GroundRules.Rule} (ready : GroundRules.Ready Γ rules)
    (paid : Normal.rows.rule ∈ rules) (trPaid : test.rule ∈ rules)
    (E : Order.EqEnv Γ) (O : Force.Preorder Γ w) (A : Foundation.Data Γ w)
    (pair : Order.pairLaw n ∈ Γ) (un : Unions Γ) (pwr : Order.closed n powerLaw ∈ Γ)
    (zero : Pf Γ (ex (empty 0)) 512) (checks : Checks Γ)
    (uniq : Decide.CheckUnique.Small Γ) (vp : Pf Γ (Force.valid w p) 512)
    (fail : LocalFailure Γ W high z t₀ η r x w.carrier w.order T₀)
    (pieces : Pieces Γ q w.carrier w.order r x t₀)
    (pq : Pf Γ (edge w p q) (2^245)) (short : Pf Γ (.mem I η) 512)
    (ord : Pf Γ (ordinalFormula I) 24)
    (ci : Pf Γ (checkAt κ I) 512) (cy : Pf Γ (checkAt Y X) 512)
    (first : Pf Γ (memAt w p t Y) e)
    (go : ∀ {m} {Δ : List (HF.Formula m)} {f : Fin n → Fin m}, Force.extend f Γ Δ →
      ∀ q bound R y, Pf Δ (Force.valid (w.map f) q) 0 → Pf Δ (edge (w.map f) q (f p)) 0 →
        Table Δ test (params (w.map f) (f κ) (f Y) (f U) (f B) (f T) (f t)) bound R →
        Pf Δ (Run (w.map f) q (f κ) (f Y) R y) 0 → Pf Δ .bot k) :
    Pf Γ .bot (max (max (max d e) (2^250)) k + 2^246 + 24000) := by
  have dc := shortChoice E A pair zero uniq vp fail pieces pq ci short
  exact pad (LocalMoves.runAt (GoodMoves.total moves A O vp first) ready paid trPaid
    E O A pair un pwr zero checks uniq vp ord ci cy dc first go) (by omega)

end Dependent.Transition
end Q5Bounds.Frontend.SetProof.HeadForcing
end

