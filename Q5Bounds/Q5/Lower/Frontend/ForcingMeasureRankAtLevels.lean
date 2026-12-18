import Q5Bounds.Q5.Lower.Frontend.ForcingMeasureLevels

/-! # Using both selected names in the proof of the rank sentence -/
noncomputable section
namespace Q5Bounds.Frontend.SetProof.Measure.Seed.Support.Pick
open Q5Bounds.Q5.Lower
open LaverWA0 VonNeumannArithmetic
open GraphKit (depth)
open Force (Pf T Site tr Bundle checkAt)
open Search.Reflection.Operation
open Search.Reflection.Operation.Forward.Joint
open Prepared.Bearing
open Pinned (targetSite)
open SetArithmetic (rename two)
open Superhuge (domain)
open CodeInduction
variable {n h : Nat} {Γ : List (HF.Formula n)} {w : Site n}
    {p L R : Fin n} {ρ : Fin 7 → Fin n} {Ω : List (HF.Formula 1)} {α : Fin 19 → Fin n}

attribute [local irreducible] Force.tr

open private divide from Q5Bounds.Q5.Lower.Frontend.ForcingMeasureChosen

theorem rankAfterSelections
    (i : Force.extend α (HeadSite.expanded (setupTheory Ω)) Γ)
    (col : Atoms.Equation.Instances Ω)
    (a : Selections Γ (targetSite α) ρ L R)
    (v : Pf Γ (Force.valid (targetSite α) p) T)
    (nt : ∀ i, Pf Γ (Force.named (targetSite α) (ρ i)) T)
    (ck : Pf Γ (checkAt (ρ 1) (α 6)) h) (cl : Pf Γ (checkAt (ρ 2) (α 8)) h)
    (one : Pf Γ (tr (targetSite α) p (two L (ρ 2)) covers) h)
    (twoLevels : Pf Γ (tr (targetSite α) p (two R (ρ 2)) families) h)
    (enough : 2*T+4700 ≤ h)
    (branch : Bundle.Ready Γ (targetSite α) p ρ [domain 4 1 2, defines 3 4 5 6] (h+6080) →
        Bundle Γ (targetSite α) p ρ remaining (h+6080)) :
    Pf Γ (tr (targetSite α) p (fun _ => ρ 0) inRank) (h+6137) := by
  have site := Pinned.siteAt i (setupSite col)
  have dom : Pf Γ (tr (targetSite α) p ρ (domain 4 1 2)) (h+2400) :=
    domainAt site.order v nt a.left a.dom one (by omega)
  have fam := coverDomain site.order v nt a.right dom (Force.pad twoLevels (by omega))
    (by omega)
  have defn : Pf Γ (tr (targetSite α) p ρ (defines 3 4 5 6)) (h+6080) :=
    measureAt site.order v nt a.right a.measure fam (by omega)
  have ready : Bundle.Ready Γ (targetSite α) p ρ [domain 4 1 2, defines 3 4 5 6] (h+6080) := by
    refine ⟨⟨fun b hb => ?_⟩,v,nt⟩
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hb
    rcases hb with rfl | rfl
    · exact Force.pad dom (by omega)
    exact defn
  have all : Bundle.Ready Γ (targetSite α) p ρ residual (h+6080) := by
    refine ⟨⟨fun b hb => ?_⟩,v,nt⟩
    rcases divide b hb with rfl | rfl | hb'
    · exact Force.pad dom (by omega)
    · exact defn
    exact (branch ready).lookup _ hb'
  exact rankAtHead i col all (Force.pad ck (by omega)) (Force.pad cl (by omega)) (by omega)

end Q5Bounds.Frontend.SetProof.Measure.Seed.Support.Pick
end
