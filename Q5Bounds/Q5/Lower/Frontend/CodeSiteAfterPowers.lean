import Q5Bounds.Q5.Lower.Frontend.CodeSiteMeasureFive
import Q5Bounds.Q5.Lower.Frontend.CodeSitePureInputs
import Q5Bounds.Q5.Lower.Frontend.CodeSiteNumericTailLaws
import Q5Bounds.Q5.Lower.Frontend.CodeSiteNumericBinderSigns
import Q5Bounds.Q5.Lower.Frontend.CodeSiteSelectorStageFirst

/-! # The remaining tests on the concrete upper level and numerical predicate -/
noncomputable section
namespace Q5Bounds.Frontend.SetProof.Search.Reflection.Operation.Forward.Joint.Lookup.Listing
open Q5Bounds.Q5.Lower
open LaverWA0 VonNeumannArithmetic
open CodeInduction
open SetArithmetic (rename)
open GraphKit (depth)
open Measure.Pinned (targetSite)
open Prepared.Bearing.HeadSite (expanded)
open Force (Pf T checkAt tr)
variable {ps : List (HF.Formula 5)}

attribute [local irreducible] Force.tr Force.checkAt

/-- A local target for the superhuge assertion. The six live names and
their five full power laws are available at a single pin. -/
def AfterPowers (ps : List (HF.Formula 5)) : Prop :=
  ∀ {n} {Γ : List (HF.Formula n)} {α : Fin 19 → Fin n},
    Force.extend α (expanded (target (site (Funded.inputs ps)))) Γ →
    ∀ {B W M}, Universe Γ α B W M →
    ∀ L H, Universe Γ (Upper.index α L) H W M →
    ∀ t : Fin 6 → Fin n, Pf Γ (checkAt (t 0) (α 8)) 0 → Upper.Chain Γ α L t →
      Pf Γ (tr (targetSite α) (α 13) (fun _ => B) Measure.inRank) (320*T+2^242)

open private Line.Ground.depth_bound from Q5Bounds.Q5.Lower.Frontend.CodeLineGround

theorem AfterPowers.test (branch : AfterPowers ps)
    (decision : Upper.AtHead (Funded.inputs ps)) : Test (Funded.inputs ps) Measure.inRank := by
  intro n Γ α e B W M un
  let q := tr (targetSite α) (α 13) (fun _ => B) Measure.inRank
  let r := q.imp .bot
  let j := Force.addContext Γ r
  have no : Pf (r::Γ) r 0 := Force.get List.mem_cons_self
  have out : Pf (r::Γ) .bot (max (320*T+2^242+1) T + 2^145) := by
    refine Upper.five (ps:=ps) (Force.comp e j) (un.map j) decision ?_
    intro m Δ f i L H high t check chain
    have yes := branch (Force.comp (Force.comp e j) i) ((un.map j).map i) L H high t check chain
    have denied := Force.carry i no
    unfold r q at denied
    rw [rename,tr,Line.Ground.renameTranslate] at denied
    unfold tr at yes
    exact Force.ap denied yes
  apply out.impI.classical.enlarge _ (by decide)
  have h : depth q ≤ 86 + 4 * depth Measure.inRank := by
    unfold q tr
    exact Line.Ground.depth_bound ..
  have bound := Measure.rankDepth
  simp only [r,price,Force.K,depth]
  omega

end Q5Bounds.Frontend.SetProof.Search.Reflection.Operation.Forward.Joint.Lookup.Listing

namespace Q5Bounds.Frontend.SetProof.Search.Reflection.Operation.Forward.Joint.Lookup.Funded
open Q5Bounds.Q5.Lower LaverWA0 CodeInduction
open Prepared.Comparison.Root
variable {ps : List (HF.Formula 5)}

/-- On this predicate the singleton and all seventeen tests have
already been checked. The scanner must use that very predicate. -/
theorem ofScan
    (scan : ScanTables (adjoinF :: extra ps) Prepared.Tag.rankF (Proof.combined Proof.Rest.rest)) :
    Positive ps :=
  ⟨Proof.Rest.rest,Proof.Rest.small.trans (by decide),
    fun f => BindingLaw.head (Proof.Initial.forBook f.toBook),scan,Proof.Rest.verifiedCore⟩

theorem ofWindow
    (lower : Listing.Power.Recode.AtHead (inputs ps))
    (upper : Listing.Upper.AtHead (inputs ps))
    (coll : Listing.Test (inputs ps) Prepared.Tag.collectionF)
    (sel : Listing.Transversal.WindowChecks (inputs ps))
    (powers : Listing.AfterPowers ps) : Listing.Remaining (inputs ps) :=
  ⟨lower,coll,selectorOfWindow sel,powers.test upper⟩

end Q5Bounds.Frontend.SetProof.Search.Reflection.Operation.Forward.Joint.Lookup.Funded
end
