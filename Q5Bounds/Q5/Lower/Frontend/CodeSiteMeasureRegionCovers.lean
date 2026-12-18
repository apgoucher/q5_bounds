import Q5Bounds.Q5.Lower.Frontend.CodeSiteMeasureFive

/-! # Two covering sets from the first two links of the power chain

Write l for the check of λ and X, Y for the next two names in the
same chain. At the original condition the first power law says that
every subset of l belongs to X. If all members of a family F are
subsets of l, apply that first law to each member to get F ⊆ X.
The second law gives F ∈ Y. These are exactly the two covering
premises of rankAfterSelections, with separate bounds X and Y.

Slot 0 holds Y, slot 1 holds X and slot 2 holds l. The unused slot
of each power law carries the remaining name. This permits both
deductions in a single bundle with the original name assignment.
-/
noncomputable section
namespace Q5Bounds.Frontend.SetProof.Search.Reflection.Operation.Forward.Joint.Lookup.Listing.Upper
open Q5Bounds.Q5.Lower
open LaverWA0 VonNeumannArithmetic
open CodeInduction
open SetArithmetic (rename two three)
open GraphKit (depth)
open Measure.Pinned (targetSite validAt)
open Measure.Seed.Support.Pick (covers families)
open Measure (Pr specialize take ap)
open Prepared.Bearing.HeadSite (expanded)
open Force (Pf T pad named tr Bundle)
open Superhuge (subset both)
open private Force.trRename from Q5Bounds.Q5.Lower.Frontend.CodeSetForceProof
open private basis from Q5Bounds.Q5.Lower.Frontend.CodeSiteRankDown
variable {n : Nat} {Γ : List (HF.Formula n)} {Ω : List (HF.Formula 1)}
    {α : Fin 19 → Fin n} {L : Fin n} {t : Fin 6 → Fin n}

private def links : List (HF.Formula 3) :=
  [rename (three 1 2 0) Power.claim, Power.claim]

private theorem subsets : Pr links (rename (two 1 2) covers) 64 := by
  let Δ := subset (0 : Fin 4) 3 :: links.map (rename Fin.succ)
  have law : Pr Δ (.all (both (.mem 0 3) (subset 0 4))) 0 :=
    take (.tail _ List.mem_cons_self)
  have a : Pr Δ (both (.mem 0 2) (subset 0 3)) 2 :=
    specialize law 0 (by decide)
  have b := ap (a.right (by decide)) (take (d:=0) List.mem_cons_self)
  exact b.impI.allI.enlarge (by decide) (by decide)

private theorem collections : Pr links (rename (two 0 2) families) 64 := by
  let Δ := HF.Formula.all (.imp (.mem 0 1) (subset 0 (4 : Fin 5))) :: links.map (rename Fin.succ)
  let Ξ := (HF.Formula.mem 0 1 : HF.Formula 5) :: Δ.map (rename Fin.succ)
  have law : Pr Ξ (.all (both (.mem 0 4) (subset 0 5))) 0 :=
    take (.tail _ (.tail _ List.mem_cons_self))
  have a : Pr Ξ (both (.mem 0 3) (subset 0 4)) 2 :=
    specialize law 0 (by decide)
  have hyp : Pr Ξ (.all (.imp (.mem 0 2) (subset 0 5))) 0 :=
    take (.tail _ List.mem_cons_self)
  have item : Pr Ξ (.imp (.mem 0 1) (subset 0 4)) 2 :=
    specialize hyp 0 (by decide)
  have b := ap (a.right (by decide)) (ap item (take (d:=0) List.mem_cons_self))
  have sub : Pr Δ (subset 0 2) 33 := b.impI.allI.enlarge (by decide) (by decide)
  have upper : Pr Δ (.all (both (.mem 0 2) (subset 0 3))) 0 :=
    take (.tail _ (.tail _ List.mem_cons_self))
  have c : Pr Δ (both (.mem 0 1) (subset 0 2)) 2 :=
    specialize upper 0 (by decide)
  exact (ap (c.right (by decide)) sub).impI.allI.enlarge (by decide) (by decide)

attribute [local irreducible] Force.tr

theorem Chain.covering (c : Chain Γ α L t)
    (e : Force.extend α (expanded (target (site Ω))) Γ) :
    Pf Γ (tr (targetSite α) (α 13) (two (t 1) (t 0)) covers) (51*T+1280) ∧
    Pf Γ (tr (targetSite α) (α 13) (two (t 2) (t 0)) families) (51*T+1280) := by
  let σ := three (t 2) (t 1) (t 0)
  have live (i : Fin 6) : Pf Γ (named (targetSite α) (t i)) T :=
    pad (c.inside i).live (by decide)
  have slots : ∀ i, Pf Γ (named (targetSite α) (σ i)) T :=
    Fin.cases (live 2) (Fin.cases (live 1) (Fin.cases (live 0) (fun i => i.elim0)))
  have r : Bundle.Ready Γ (targetSite α) (α 13) σ links (51*T) := by
    refine ⟨⟨fun q h => ?_⟩,validAt e,slots⟩
    rcases List.mem_cons.mp h with rfl | h
    · rw [Force.trRename,SetArithmetic.three_map]
      exact c.powerAt e 0 (t 2)
    obtain rfl := List.mem_singleton.mp h
    exact c.powerAt e 1 (t 0)
  have sm : ∀ q ∈ links, depth q ≤ 2^220 := by
    simp only [links,List.mem_cons,List.not_mem_nil,or_false]
    intro q h
    rcases h with rfl | rfl <;> decide
  have a := r.force subsets le_rfl sm (basis e).order (by decide)
  have b := r.force collections le_rfl sm (basis e).order (by decide)
  rw [Force.trRename,SetArithmetic.two_map] at a b
  exact ⟨a,b⟩

end Q5Bounds.Frontend.SetProof.Search.Reflection.Operation.Forward.Joint.Lookup.Listing.Upper
end
