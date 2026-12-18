import Q5Bounds.Q5.Lower.Frontend.CodeSiteMeasureCompareLaws
import Q5Bounds.Q5.Lower.Frontend.CodeSiteMeasureCompareTrace

/-! # The height of the lower listing at the common forcing condition -/
noncomputable section
namespace Q5Bounds.Frontend.SetProof.Measure.Seed.Support.Pick.Comparison
open Q5Bounds.Q5.Lower
open LaverWA0 VonNeumannArithmetic
open Q5Bounds.Theory (ordinalFormula transitiveFormula)
open CodeInduction
open Superhuge (uncountableCardinal)
open Q5Bounds.Frontend.SetProof.Order (closed EqEnv)
open SetArithmetic (rename two)
open Force (Pf T Site tr Bundle)
open GraphKit (depth)
open Search.Reflection
open Search.Reflection.Operation
open Search.Reflection.Operation.Forward.Joint
open Search.Reflection.Operation.Forward.Joint.Lookup
open Prepared.Bearing
open Pinned (targetSite)
open private Line.downF from Q5Bounds.Q5.Lower.Frontend.CodeRegion
open private Force.trRename from Q5Bounds.Q5.Lower.Frontend.CodeSetForceProof
open private Listing.basis from Q5Bounds.Q5.Lower.Frontend.CodeSiteRankDown

variable {n h : Nat} {Γ : List (HF.Formula n)} {w : Site n} {ρ : Fin 7 → Fin n}
  {p W M : Fin n} {α : Fin 19 → Fin n} {Ω : List (HF.Formula 1)}

attribute [local irreducible] Force.tr

private theorem costTests : ∀ q ∈ tests, depth q ≤ 2^220 := by
  simp only [tests,List.forall_mem_cons,List.not_mem_nil,IsEmpty.forall_iff,implies_true,and_true]
  decide +kernel

private theorem useClosed {q : HF.Formula 0} (a : Pf Γ (tr w p Fin.elim0 q) h) :
    Pf Γ (tr w p ρ (closed 7 q)) h := by
  rw [closed,Force.trRename,show ρ ∘ Fin.elim0 = (Fin.elim0 : Fin 0 → Fin n)
    from funext (fun i => i.elim0)]
  exact a

theorem height (A : Foundation.Data Γ w) (C : Decide.NameClosure Γ w)
    (E : EqEnv Γ) (r : GroundRules.Ready Γ rules) (v : Pf Γ (Force.valid w p) T)
    (names : ∀ i, Pf Γ (Force.named w (ρ i)) T)
    (t : Pf Γ (tr w p ρ (transitiveFormula 0)) h)
    (card : Pf Γ (tr w p ρ (uncountableCardinal 1)) h)
    (edge : Pf Γ (tr w p ρ (.mem 1 2)) h)
    (lo : Pf Γ (tr w p ρ (low 0 1)) h)
    (fixedBelow : Pf Γ (tr w p ρ (.imp (.mem 1 0) (.eq 1 2))) h)
    (large : Foundation.D + 42 ≤ h) :
    Pf Γ (tr w p ρ (ordinals 0 1)) (h+10240) := by
  have eq : ForcedUnique.Equalities Γ w p h :=
    ForcedUnique.equalities A C v (le_trans (by decide) large)
  have b : Bundle.Ready Γ w p ρ tests h := by
    refine ⟨⟨fun q m => ?_⟩,v,names⟩
    simp only [tests,List.mem_cons,List.not_mem_nil,or_false] at m
    rcases m with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
    · exact useClosed eq.refl
    · exact useClosed eq.symm
    · exact useClosed eq.trans
    · exact useClosed eq.mem
    · exact useClosed eq.ext
    · exact Force.pad (innerAt A E r ρ p) large
    · exact Force.pad (outerAt A E r ρ p) (le_trans (by decide) large)
    · exact t
    · exact card
    · exact edge
    · exact lo
    · exact fixedBelow
  exact b.force trace le_rfl costTests A.order (le_trans (by decide) large)

private theorem transpose : Pr [Line.downF] (transitiveFormula 0) 18 := by
  let Δ := HF.Formula.mem (0 : Fin 3) 1 ::
    (HF.Formula.mem 0 1 :: [Line.downF].map (rename Fin.succ)).map (rename Fin.succ)
  have c : Pr Δ (.all (.all (.imp (.mem 1 4) (.imp (.mem 0 1) (.mem 0 4))))) 0 :=
    take (.tail _ (.tail _ List.mem_cons_self))
  have t : Pr Δ (.imp (.mem 1 2) (.imp (.mem 0 1) (.mem 0 2))) 4 :=
    specialize (specialize c 1 (by decide)) 0 (by decide)
  have x : Pr Δ (.mem 1 2) 0 := take (.tail _ List.mem_cons_self)
  have y : Pr Δ (.mem 0 1) 0 := take List.mem_cons_self
  exact (ap (ap t x) y).impI.allI.impI.allI.enlarge (by decide) le_rfl

open Order.Compose.Joint.Ordinals (headClosed)

theorem lowerAt (i : Force.extend α (HeadSite.expanded (target (site Ω))) Γ)
    (u : Listing.Universe Γ α (ρ 0) W M) :
    Pf Γ (tr (targetSite α) (α 13) ρ (transitiveFormula 0)) (2^251+360) := by
  have b : Bundle.Ready Γ (targetSite α) (α 13) (fun _ => ρ 0) [Line.downF] (2^251) := by
    refine ⟨⟨fun q h => ?_⟩,Pinned.validAt i,fun _ => Force.pad u.name (by decide)⟩
    obtain rfl := List.mem_singleton.mp h
    exact Listing.transitivePart Ω i u
  have sm : ∀ q ∈ [Line.downF], depth q ≤ 2^220 := by
    intro q j
    obtain rfl := List.mem_singleton.mp j
    decide
  rw [show transitiveFormula (0 : Fin 7) = rename (fun _ => 0) (transitiveFormula (0 : Fin 1))
    from rfl, Force.trRename]
  exact b.force transpose le_rfl sm (Listing.basis i).order (by decide)

/-- Both ordinal premises of rankAtHeight, retaining the original head.
The two ground induction registrations are needed only in the input theory. -/
theorem heightAt (i : Force.extend α (HeadSite.expanded (target (site Ω))) Γ)
    (paid : ∀ r ∈ rules, closedAtInput r.sentence ∈ Ω)
    (u : Listing.Universe Γ α (ρ 0) W M)
    (names : ∀ j, Pf Γ (Force.named (targetSite α) (ρ j)) T)
    (ck : Pf Γ (Force.checkAt (ρ 1) (α 6)) (318*T))
    (cl : Pf Γ (Force.checkAt (ρ 2) (α 8)) (318*T))
    (card : Pf Γ (tr (targetSite α) (α 13) ρ (uncountableCardinal 1)) (319*T))
    (lo : Pf Γ (tr (targetSite α) (α 13) ρ (low 0 1)) (319*T))
    (fixedBelow : Pf Γ (tr (targetSite α) (α 13) ρ (.imp (.mem 1 0) (.eq 1 2))) (319*T)) :
    Pf Γ (tr (targetSite α) (α 13) ρ (transitiveFormula 0)) (320*T) ∧
    Pf Γ (tr (targetSite α) (α 13) ρ (ordinals 0 1)) (320*T) := by
  have c := (headClosed (setupTheory (HeadSite.Five.initial (site Ω)))).map i
  have r : GroundRules.Ready Γ rules := fun a h =>
    c _ (setupKept (HeadSite.Five.keptInitial (retained (.tail _ (.tail _ (paid a h))))))
  have t := lowerAt (ρ:=ρ) i u
  have col := collectionInputs (Operation.base (full (Forward.Joint.augment (baseList (site Ω)))))
  have edge := cardEdgeAtHead ρ i col (Pinned.validAt i) ck cl
  exact ⟨Force.pad t (by decide), Force.pad
    (height (Listing.basis i) u.closure u.data.low.ground.equality r (Pinned.validAt i)
      names (Force.pad t (by decide)) card (Force.pad edge (by decide)) lo fixedBelow
        (by decide)) (by decide)⟩

end Q5Bounds.Frontend.SetProof.Measure.Seed.Support.Pick.Comparison
end
