import Q5Bounds.Q5.Lower.Frontend.CodeSiteBuildBare
import Q5Bounds.Q5.Lower.Frontend.CodeSiteTarget
import Q5Bounds.Q5.Lower.Frontend.ForcingHeadSitePlan
import Q5Bounds.Q5.Lower.Frontend.ForcingMeasurePinHead
import Q5Bounds.Q5.Lower.Frontend.CodeForceBundle

/-! # Citing the rank at the actual last condition

The two facts must concern the same name, condition and forcing order.
The proof may choose the name in an extension of the 19-slot context.
It can discharge that extension after existential introduction.
-/
noncomputable section
namespace Q5Bounds.Frontend.SetProof.Search.Reflection.Operation.Forward.Joint.Lookup
open Q5Bounds.Q5.Lower
open LaverWA0 VonNeumannArithmetic
open CodeInduction
open Force
open GraphKit (depth depth_rename depth_and depth_ex)
open SetArithmetic (rename)
open Prepared.Bearing.HeadSite (expanded atHead)
open Prepared.Construct (bare bareSize)
open Measure.Pinned (targetSite)
open private Force.trRename from Q5Bounds.Q5.Lower.Frontend.CodeSetForceProof
open private renameId from Q5Bounds.Q5.Lower.Frontend.CodeSetBlock
variable {n h : Nat} {Γ : List (HF.Formula n)} {α : Fin 19 → Fin n}
  {G : HF.Formula 1} {Ω : List (HF.Formula 1)} {U : Fin n}

def rankLaw (G : HF.Formula 1) := closedAtInput (bare G)

theorem rankLawSize (sm : depth G ≤ 2^245) : depth (rankLaw G) ≤ 2^246 := by
  rw [rankLaw,closedAtInput,depth_rename]
  exact bareSize sm

private theorem introduce (sm : depth G ≤ 2^219) :
    Deriv [Line.regionF,G] (rankLaw G) (4*2^220) 36 := by
  have v := Line.region_depth
  have a : Deriv [Line.regionF,G] Line.regionF (4*2^220) 0 :=
    (Deriv.hyp List.mem_cons_self).enlarge (Nat.zero_le _) le_rfl
  have b : Deriv [Line.regionF,G] G (4*2^220) 0 :=
    (Deriv.hyp (.tail _ List.mem_cons_self)).enlarge (Nat.zero_le _) le_rfl
  have u := a.andI b (by rw [price,depth_and]; omega)
  rw [rankLaw,closedAtInput,bare,show (Fin.elim0 : Fin 0 → Fin 1) = Fin.succ
    from funext fun z => z.elim0]
  exact u.exFresh (by rw [price,depth_ex,depth_and]; omega)

attribute [local irreducible] Force.tr

theorem namedRank (sm : depth G ≤ 2^219)
    (e : Force.extend α (expanded (target (site Ω))) Γ)
    (u : Pf Γ (named (targetSite α) U) T)
    (reg : Pf Γ (tr (targetSite α) (α 13) (fun _ => U) Line.regionF) h)
    (ok : Pf Γ (tr (targetSite α) (α 13) (fun _ => U) G) h)
    (enough : 2*T ≤ h) :
    Pf Γ (rename α (atHead (rankLaw G))) (h+720) := by
  have ready : Bundle.Ready Γ (targetSite α) (α 13) (fun _ => U) [Line.regionF,G] h := by
    refine ⟨⟨fun q j => ?_⟩, Measure.Pinned.validAt e, fun _ => u⟩
    rcases List.mem_cons.mp j with rfl | j
    · exact reg
    obtain rfl := List.mem_singleton.mp j
    exact ok
  have small : ∀ q ∈ [Line.regionF,G], depth q ≤ 2^220 := by
    intro q i
    rcases List.mem_cons.mp i with rfl | j
    · exact Line.region_depth.trans (by decide)
    obtain rfl := List.mem_singleton.mp j
    exact sm.trans (by decide)
  let baseΩ := full (Joint.augment (baseList (site Ω)))
  have laws := Measure.Pinned.siteAt e (setupSite (collectionInputs (Operation.base baseΩ)))
  have r := ready.force (introduce sm) le_rfl small laws.order enough
  rw [rankLaw,closedAtInput,Force.trRename,show (fun _ : Fin 1 => U) ∘ Fin.elim0 = Fin.elim0
    from funext fun z => z.elim0] at r
  rw [atHead,rankLaw,closedAtInput,Force.trRename,
    show (fun _ : Fin 1 => (17 : Fin 19)) ∘ Fin.elim0 = Fin.elim0
      from funext fun z => z.elim0,tr,Line.Ground.renameTranslate,
    show α ∘ Fin.elim0 = Fin.elim0 from funext fun z => z.elim0]
  rw [tr] at r
  exact r

def atRank (Ω : List (HF.Formula 1)) (G : HF.Formula 1) :=
  Pf (expanded (target (site Ω))) (atHead (rankLaw G)) (floorHeight-630)

theorem rankAtSite (sm : depth G ≤ 2^245) (h : atRank Ω G) :
    Pf (Prepared.localAt (target (site Ω)) Prepared.Bearing.HeadSite.R)
      (tr Prepared.location 0 Prepared.checkSlots (rankLaw G)) floorHeight :=
  Prepared.Bearing.HeadSite.fromHead (rankLawSize sm) h

end Q5Bounds.Frontend.SetProof.Search.Reflection.Operation.Forward.Joint.Lookup
end
