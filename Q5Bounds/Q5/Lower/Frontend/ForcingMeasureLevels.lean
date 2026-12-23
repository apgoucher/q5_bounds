import Q5Bounds.Q5.Lower.Frontend.ForcingMeasureChosen

/-! # Covering the two levels before either selection

The first level contains every subset of λ. The second contains every
family of subsets of λ. In particular, every subset of the selected
domain is in the second level, independently of which name was chosen.
-/
noncomputable section
namespace Q5Bounds.Frontend.SetProof.Measure.Seed.Support.Pick
open Q5Bounds.Q5.Lower
open LaverWA0 VonNeumannArithmetic
open GraphKit (depth depth_and)
open Force (Pf T Site tr Bundle checkAt)
open Search.Reflection.Operation
open Search.Reflection.Operation.Forward.Joint
open Prepared.Bearing
open Pinned (targetSite)
open SetArithmetic (rename two three)
open Superhuge (subset both)
open Two (domain orderType)
open CodeInduction
open private smallFilter from Q5Bounds.Q5.Lower.Frontend.ForcingMeasureSelection
open private Force.trRename from Q5Bounds.Q5.Lower.Frontend.CodeSetForceProof

variable {n h : Nat} {Γ : List (HF.Formula n)} {w : Site n}
    {p L R : Fin n} {ρ : Fin 7 → Fin n} {Ω : List (HF.Formula 1)} {α : Fin 19 → Fin n}

def addFilters (Ω : List (HF.Formula 1)) :=
  closedAtInput (Filter.law (filterOn domainQ)) ::
  closedAtInput (Filter.law (filterOn seedQ)) :: Ω

theorem added (Ω : List (HF.Formula 1)) : FilterLaws (addFilters Ω) :=
  ⟨List.mem_cons_self,.tail _ List.mem_cons_self⟩

theorem background (b : Background Ω) : Background (addFilters Ω) := by
  have c := b.consClosed (Filter.atSetup ((smallFilter seedSmall).trans (by decide))) (by decide) (by decide)
  exact c.consClosed (Filter.atSetup ((smallFilter domainSmall).trans (by decide))) (by decide) (by decide)

def families : HF.Formula 2 :=
  .all (.imp (.all (.imp (.mem 0 1) (subset 0 3))) (.mem 0 1))

/-- Slots are the selected domain, κ, λ and the second level. -/
private def premises : List (HF.Formula 4) := [domain 0 1 2, rename (two 3 2) families]

private theorem covered : Pr premises (rename (two 3 0) covers) 64 := by
  let H := subset (0 : Fin 5) 1
  let Γ := H :: premises.map (rename Fin.succ)
  let Δ := (HF.Formula.mem 0 1 : HF.Formula 6) :: Γ.map (rename Fin.succ)
  have d : Pr Δ (domain 2 3 4) 0 :=
    take (.tail _ (.tail _ List.mem_cons_self))
  have s : Pr Δ (subset 1 2) 0 := take (.tail _ List.mem_cons_self)
  have k : Pr Δ (.mem 0 1) 0 := take List.mem_cons_self
  have a : Pr Δ (.imp (.mem 0 1) (.mem 0 2)) 2 := specialize s 0 (by decide)
  have b : Pr Δ (both (.mem 0 2) (andF (subset 0 4) (orderType 0 3))) 2 :=
    specialize d 0 (by decide +kernel)
  have c : Pr Δ (subset 0 4) 51 :=
    (ap (b.left (cost (by decide +kernel))) (ap a k)).left (cost (by decide +kernel))
  have r : Pr Γ (.all (.imp (.mem 0 1) (subset 0 4))) 57 :=
    c.impI.allI.enlarge (by decide +kernel) (by decide)
  have t : Pr Γ (.all (.imp (.all (.imp (.mem 0 1) (subset 0 5))) (.mem 0 5))) 0 :=
    take (.tail _ (.tail _ List.mem_cons_self))
  have z : Pr Γ (.imp (.all (.imp (.mem 0 1) (subset 0 4))) (.mem 0 4)) 2 :=
    specialize t 0 (by decide)
  exact (ap z r).impI.allI.enlarge (by decide +kernel) (by decide)

private def four (a b c d : Fin n) : Fin 4 → Fin n := Fin.cases a (three b c d)

attribute [local irreducible] Force.tr

theorem coverDomain
    (laws : Force.Laws Γ w) (live : Pf Γ (Force.valid w p) T)
    (names : ∀ i, Pf Γ (Force.named w (ρ i)) T)
    (level : Pf Γ (Force.named w R) T)
    (a : Pf Γ (tr w p ρ (domain 4 1 2)) h)
    (b : Pf Γ (tr w p (two R (ρ 2)) families) h)
    (enough : 2*T ≤ h) :
    Pf Γ (tr w p (two R (ρ 4)) covers) (h+1280) := by
  let σ := four (ρ 4) (ρ 1) (ρ 2) R
  have slots : ∀ i, Pf Γ (Force.named w (σ i)) T :=
    Fin.cases (names 4) (Fin.cases (names 1) (Fin.cases (names 2) (Fin.cases level (fun i => i.elim0))))
  have ready : Bundle.Ready Γ w p σ premises h := by
    refine ⟨⟨fun u i => ?_⟩,live,slots⟩
    simp only [premises,List.mem_cons,List.not_mem_nil,or_false] at i
    rcases i with rfl | rfl
    · rw [show domain (4 : Fin 7) 1 2 = rename (three 4 1 2) (domain 0 1 2) from rfl,
          Force.trRename,SetArithmetic.three_map] at a
      rw [show domain (0 : Fin 4) 1 2 = rename (three 0 1 2) (domain 0 1 2) from rfl,
          Force.trRename,SetArithmetic.three_map]
      exact a
    rw [Force.trRename,SetArithmetic.two_map]
    exact b
  have c := ready.force covered le_rfl (by
    simp only [premises,List.forall_mem_cons,List.not_mem_nil,IsEmpty.forall_iff,
      implies_true,and_true]; decide +kernel) laws enough
  rw [Force.trRename,SetArithmetic.two_map] at c
  exact c

end Q5Bounds.Frontend.SetProof.Measure.Seed.Support.Pick
end
