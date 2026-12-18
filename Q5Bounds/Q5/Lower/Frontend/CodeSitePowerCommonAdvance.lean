import Q5Bounds.Q5.Lower.Frontend.CodeSitePowerCommonProject
import Q5Bounds.Q5.Lower.Frontend.CodeSitePowerCommonNext

/-! The remaining short-history obligation is closure under a mixed
condition. Once it is supplied, choose a deciding full refinement, restrict
that very refinement to the actual head, and issue all tags there. -/
noncomputable section
namespace Q5Bounds.Frontend.SetProof.Search.Reflection.Operation.Forward.Joint.Lookup.Listing.Power.Recode.Common
open Q5Bounds.Q5.Lower
open LaverWA0 VonNeumannArithmetic
open CodeInduction CodeInduction.ForcedFinish
open SetArithmetic (rename two three)
open GraphKit (depth depth_and depth_ex depth_rename)
open Order.Compose (Hit Goal done bounded)
open Force (Pf K Site get ap pad carry comp edge carryEdge carryValid)
open Atoms.EqLogic (eqAt memAt carryEq carryActive)
open Foundation (carryMem)
open Decide
open Measure.Pinned (targetSite)
open Prepared.Bearing.HeadSite (expanded)
variable {n m d e : Nat} {Γ : List (HF.Formula n)} {Δ : List (HF.Formula m)}
  {w : Site n} {f : Fin n → Fin m} {Ω : List (HF.Formula 1)}
  {U W M x y c p j q a l H s t r v u θ β : Fin n} {α : Fin 19 → Fin n}
local notation "op" => VonNeumannArithmetic.ordered

open Order.Compose (small)
open Transversal (assigned assignedMap assignedSize)
open private Line.rename_and Line.rename_ex Line.rename_comp
  from Q5Bounds.Q5.Lower.Frontend.CodeLineTheory
open private Union.opening from Q5Bounds.Q5.Lower.Frontend.CodeSiteRankUnionStageCutoff
variable {b g z h i σ j' : Fin n}

open GraphKit.Orders (carrierF edgeF cutF relationF)
open Prepared.Bearing.HeadSite.PinBuild (readCarrier rawOfMember)
open Prepared.Bearing.HeadSite.Five (cutOrder)
open private LowTag.Cut.readEdge from Q5Bounds.Q5.Lower.Frontend.CodeJointLowCompare
variable {C R κ N X D B T : Fin n}

open QuotientRows (Names cost)
open HeadForcing.Dependent (Link History)
open HeadForcing.Dependent.Transition (GoodAt StepAt)
open HeadForcing.Dependent.Transition.Short (Admits Arc Earlier issue CheckedMoves)
open GraphCollect.Assemble.Gap.Early.Index.DC.First (chainJoin)
open Force (checkAt)
variable {Y : Fin n}

structure Lower (Γ : List (HF.Formula n)) (w W : Site n) (θ v a s t B z : Fin n) : Prop where
  valid : Pf Γ (Force.valid W z) 512
  project : Pf Γ (cutF z θ v) 512
  first : Pf Γ (edge W z t) (2^244)
  past : ∀ {m} {Δ : List (HF.Formula m)} {f : Fin n → Fin m}, Force.extend f Γ Δ →
    ∀ q x Y, Pf Δ (Force.valid (w.map f) q) 512 →
    Pf Δ (edge (w.map f) q (f v)) 512 →
    Pf Δ (Force.valid (W.map f) x) 512 → Pf Δ (cutF x (f θ) q) 512 →
    Pf Δ (edge (W.map f) x (f z)) (2^239) → Pf Δ (checkAt Y x) 0 →
    Earlier Δ (w.map f) q (f a) (f s) (f B) Y QuotientRows.cost

theorem Query.advance (h : Query Ω Γ α θ H u β M t y σ C R κ p X D)
    (names : Names Γ ⟨C,R,θ,targetSite α,u,σ,y⟩ X U B T)
    (hi : Pf Γ (.mem i σ) 24) (ca : Pf Γ (checkAt a i) 24)
    (vv : Pf Γ (.mem v C) 512) (pv : Pf Γ (entry R v p) (2^239+18))
    (low : Lower Γ ⟨C,R,α 16⟩ (targetSite α) θ v a s t B z)
    (go : ∀ {m} {Δ : List (HF.Formula m)} {f : Fin n → Fin m}, Force.extend f Γ Δ →
      ∀ q Y, Pf Δ (.mem q (f C)) 512 → Pf Δ (entry (f R) q (f v)) 512 →
        Pf Δ (memAt ⟨f C,f R,f (α 16)⟩ q Y (f X)) moveBudget →
        Pf Δ (StepAt ⟨f C,f R,f (α 16)⟩ q (f a) (f s) Y
          (f U) (f B) (f T) (f D)) moveBudget → Pf Δ .bot e) :
    Pf Γ .bot (e+2^241) := by
  refine pad (h.dense (d:=e+2^240+2^109) (Force.sameContext Γ) low.valid σ i
    ?_) (by omega)
  intro m Δ f j x vx xz hit
  have a₁ := h.map j
  refine withStart (d:=e+2^240) a₁.zone a₁.slice a₁.low a₁.paid.checks vx ?_
  intro l Θ g k q X' Y start
  have jk := comp j k
  have b := h.map jk
  have live := carryValid k vx
  have parent := carryValid jk low.valid
  have vv' := carry jk vv
  have cut := carry jk low.project
  rw [Order.Compose.renCut] at cut
  have cq := pad start.cut.desc.pf (by decide : 24 ≤ 512)
  have xz' := carryEdge k xz
  have down := b.zone.projectEdge b.slice parent vv' cq cut xz'
  let Z := entry (g (f R)) q (g (f v))
  have k' := Force.addContext Θ Z
  have all := comp jk k'
  have c₁ := h.map all
  have vq : Pf (Z :: Θ) (.mem q (g (f C))) 512 := Order.extra Z start.low
  have qv : Pf (Z :: Θ) Z 512 := get List.mem_cons_self
  have xp := chainJoin c₁.order c₁.start.low (carry all vv) vq qv (carry all pv)
  have x₁ := Order.extra Z live
  have xt := chainJoin (Union.preorderAt c₁.scope) c₁.live (carryValid all low.valid)
    x₁ (Order.extra Z xz') (carryEdge all low.first)
  have got := carry (comp k k') hit
  rw [readyMap] at got
  have ck := Order.extra Z start.point
  have history : Earlier (Z :: Θ) ⟨g (f C),g (f R),g (f (α 16))⟩ q (g (f a))
      (g (f s)) (g (f B)) Y QuotientRows.cost :=
    low.past all q (g x) Y vq qv x₁ (Order.extra Z cq)
    (Order.extra Z xz') ck
  obtain ⟨base,step⟩ := c₁.next (s:=g (f s)) (names.map all) (carry all hi)
    (carryCheck all ca) vq (pad xp (by decide)) x₁ (Order.extra Z cq)
    (pad xt (by decide)) got ck history
  exact pad ((go all q Y vq qv base step).inlineProof down) (by omega)

end Q5Bounds.Frontend.SetProof.Search.Reflection.Operation.Forward.Joint.Lookup.Listing.Power.Recode.Common
end

