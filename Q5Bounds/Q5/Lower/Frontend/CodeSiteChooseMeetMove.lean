import Q5Bounds.Q5.Lower.Frontend.CodeSiteChooseOriginFirst
import Q5Bounds.Q5.Lower.Frontend.CodeSiteChooseSelector

/-! # The common selector for a pair of active rows

For the first mix take s=u, η=λ and δ=v. Both rows come from
selectors p,p' since the old head is empty. At the test (τ,t),
the guard inclusions give η∈τ and t below both selectors.
Restrict to s. Each selector lies in V_s, so j=t|s is below
both of them in the source order, and in particular j∈B.

Transport the order *table* R using the graph edge s ↦ δ. Its
definition gives the table S at δ. A second use with the carriers
gives B ↦ D. Downward closure therefore supplies a single z=Y(j).
The registered move clause for entry sends each source order edge
(j,p) to (z,Y(p)) in S. Read both edges on the same history g.

For the first head take a=j|κ. Its rank puts it in the fixed
region. Moving this cut on the edges j ↦ z, κ ↦ η, a ↦ a gives
z|η=a. Since a ⊆ j ⊆ t, shrinking the step t≤t shows t≤j and t≤a.
These are exactly the extra two comparisons in the trigger rule:
from the lower test on M, the trigger at τ yields the lower test on z.
Applying the two transported order edges at this common test then
gives equality of the active values, by MeetTest.same. No upper
validity of M is assumed anywhere in this argument.
-/
noncomputable section
namespace Q5Bounds.Frontend.SetProof.Prepared.Bearing.HeadSite.Five.Mixing
open Q5Bounds.Q5.Lower
open LaverWA0 VonNeumannArithmetic
open CodeInduction CodeInduction.ForcedFinish
open SetArithmetic (rename two three)
open GraphKit
open Force
open private Line.rename_comp Line.rename_and Line.rename_ex Line.rename_number
  from Q5Bounds.Q5.Lower.Frontend.CodeLineTheory
open Q5Bounds.Frontend.SetProof.Order
open Order.Compose
open Q5Bounds.Theory (ordinalFormula)
variable {n m d : Nat} {Γ : List (HF.Formula n)} {Δ : List (HF.Formula m)}
  {Ω : List (HF.Formula 1)} {f : Fin 19 → Fin n} {b x c L N : Fin n}

open Q5Bounds.Choice.SetForcing.Term (rowF hasF unionF)
open GraphKit.Orders (regularF cutF inLevelF dep_in dep_cut)
variable {M V H B D η e w τ i p y a : Fin n}
open GraphKit.Orders (relationF stepF dep_relation dep_step dep_triple)
open Decide PinBuild
open GroundRules (Rule Ready)
open private renameId from Q5Bounds.Q5.Lower.Frontend.CodeSetBlock
variable {s t X Y U v k g : Fin n} {Q : HF.Formula n}

open Q5Bounds.Choice.SetForcing.Certificate (tripleF)
open Q5Bounds.Choice.SetForcing.Term (consistentF)
open private Q5Bounds.Choice.SetForcing.Term.fireF from Q5Bounds.Choice.TermTest
local notation "fires" => Q5Bounds.Choice.SetForcing.Term.fireF
open GraphKit.Orders (dep_fire dep_con coordinateF)
open Greatest.Permutation (Row openRow)
variable {δ r z τ' i' x' b' j k' l h : Fin n}
variable {R S y' p' u : Fin n}
open Source.Forcing.Realize (tests)
open Measure.Pinned (Registry)
open private Five.arrows Five.Arrows Five.Arrows.gr Five.Arrows.down
  Five.Arrows.first Five.Arrows.second Five.eqs Five.carrierImages
  from Q5Bounds.Q5.Lower.Frontend.CodeSiteChooseGraph

structure Winning (Γ : List (HF.Formula n)) (g B D e s δ η τ t y y' l z : Fin n) : Prop where
  source : Pf Γ (.mem l B) 0
  image : Pf Γ (.mem z D) 0
  linked : Pf Γ (entry e l z) 0
  later : Pf Γ (.mem η τ) 0
  cut : Pf Γ (cutF t s l) 0
  below : Pf Γ (stepF g τ t l) 0
  left : Pf Γ (stepF g δ z y) (2^245)
  right : Pf Γ (stepF g δ z y') (2^245)

theorem Winning.map {j : Fin n → Fin m} (u : Winning Γ g B D e s δ η τ t y y' l z)
    (v : Force.extend j Γ Δ) :
    Winning Δ (j g) (j B) (j D) (j e) (j s) (j δ) (j η) (j τ) (j t)
      (j y) (j y') (j l) (j z) := by
  have h := carry v u.cut
  rw [renCut] at h
  exact ⟨carry v u.source,carry v u.image,carry v u.linked,carry v u.later,h,
    stepCarry v u.below,stepCarry v u.left,stepCarry v u.right⟩

open private Measure.Pinned.Signed.sendTri Measure.Pinned.Signed.tri
  from Q5Bounds.Q5.Lower.Frontend.ForcingSignedMoves

theorem transportOrder (i : Force.extend f (context (setupTheory Ω)) Γ)
    (src : Five.Table Γ B R s) (dst : Five.Table Γ D S δ)
    (sd : Pf Γ (entry (f 10) s δ) 512)
    (lz : Pf Γ (entry (f 10) l z) 0)
    (py : Pf Γ (entry (f 10) p y) 12500)
    (pr : Pf Γ (entry R l p) (2^160)) :
    Pf Γ (entry S z y) (2^160+98) := by
  let Φ := entry (0 : Fin 3) 1 2
  have m : Clause.move Φ ∈ tests.clauses := List.mem_append_left _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ List.mem_cons_self)))))
  have r := Five.arrows (j:=graphMap f) (graphFacts i).2
  have H := Five.Arrows.gr r
  have im := H.maps (Five.eqs i) Measure.Pinned.orderDef (h:=1024) (by decide)
    (u:=s) (v:=δ) (z:=R) (j:=S)
    (pad sd (by decide)) (pad src.order (by decide)) (pad dst.order (by decide))
  exact Measure.Pinned.Signed.sendTri (h:=2^160) H m (of_decide_eq_true rfl)
    (by decide) (x:=R) (x':=S) (y:=l) (y':=z) (z:=p) (z':=y)
    (pad im (by decide)) (pad lz (by decide)) (pad py (by decide)) pr

end Q5Bounds.Frontend.SetProof.Prepared.Bearing.HeadSite.Five.Mixing
end
