import Q5Bounds.Q5.Lower.Frontend.CodeForcedUniqueClose
import Q5Bounds.Q5.Lower.Frontend.CodeForcedUnique

/-! # Forced uniqueness from the checked-index argument

Cut uniqueness for addition into the proof for multiplication before
translation. Only equality, Extensionality and the closed comparison law
need forcing. The site supplies the last law by ground induction.
-/
noncomputable section
namespace Q5Bounds.Frontend.SetProof.Search.Reflection.ForcedUnique
open Q5Bounds.Q5.Lower
open LaverWA0 VonNeumannArithmetic
open CodeInduction
open GraphKit (depth)
open GroundMatrix.Terms
open Force Decide
variable {n d : Nat} {Γ : List (HF.Formula n)} {w : Site n} {p : Fin n}

attribute [local irreducible] Force.tr

theorem Source.productProof :
    Deriv Source.theory Multiplication.uniqueF Addition.cap 8659 := by
  apply (Source.pureAdd.cut Source.pureMul).enlarge _ le_rfl
  rw [price,depth,addDepth,Multiplication.uniqueDepth]
  exact of_decide_eq_true rfl

private theorem sourceDepth : ∀ u ∈ Source.theory, depth u ≤ 2^238 := by
  intro u hu
  simp only [Source.theory,NumberLaws.Pure.theory,List.mem_cons,List.not_mem_nil,or_false] at hu
  rcases hu with rfl | rfl | rfl | rfl | rfl | rfl
  · exact Indices.depthLaw.trans (by decide)
  all_goals exact of_decide_eq_true rfl

private theorem translateOne {φ : HF.Formula 0} (L : Laws Γ w)
    (v : Pf Γ (Force.valid w p) T)
    (h : ∀ u ∈ Source.theory, Pf Γ (tr w p Fin.elim0 u) (2^250+250))
    (t : Deriv Source.theory φ Addition.cap d) :
    Pf Γ (tr w p Fin.elim0 φ) (2^250+250+20*d) :=
  forceFromBound (cap:=2^238) (base:=3*T) (by decide) (by decide)
    (persistBound (by decide) (by decide)) (dneBound (by decide) (by decide))
    t (by decide) sourceDepth L v (fun i => i.elim0) h (by decide)

theorem ofIndices (A : Foundation.Data Γ w) (C : NameClosure Γ w)
    (v : Pf Γ (Force.valid w p) T)
    (law : Pf Γ (tr w p Fin.elim0 Indices.law) (2^250+250)) :
    Results Γ w p (2^250+173430) := by
  have e := equalities (h:=2^250+250) A C v (by decide)
  have h : ∀ u ∈ Source.theory, Pf Γ (tr w p Fin.elim0 u) (2^250+250) := by
    intro u hu
    simp only [Source.theory,NumberLaws.Pure.theory,List.mem_cons,List.not_mem_nil,or_false] at hu
    rcases hu with rfl | rfl | rfl | rfl | rfl | rfl
    · exact law
    · exact e.refl
    · exact e.symm
    · exact e.trans
    · exact e.mem
    · exact e.ext
  exact ⟨pad (translateOne A.order v h Source.pureAdd) (by decide),
    translateOne A.order v h Source.productProof⟩

variable {Ω : List (HF.Formula 1)}

theorem setup {g : Fin 12 → Fin n} (i : Atoms.Equation.Instances Ω)
    (h : closedAtInput Indices.ax ∈ Ω) (e : Force.extend g (atSite (setupTheory Ω)) Γ)
    (v : Pf Γ (Force.valid (progressSite.map g) p) T) :
    Results Γ (progressSite.map g) p (2^250+173430) :=
  ofIndices ((setupSite i).data.map e) (NameClosure.map (NameClosure.atSite (orderInputs Ω)) e)
    v (Indices.setup i h e p)

theorem built {g : Fin 12 → Fin n}
    (e : Force.extend g (atSite (setupTheory (withCollection (Indices.augment Ω)))) Γ)
    (v : Pf Γ (Force.valid (progressSite.map g) p) T) :
    Results Γ (progressSite.map g) p (2^250+173430) :=
  setup (collectionInputs _) (collectionKept List.mem_cons_self) e v

end Q5Bounds.Frontend.SetProof.Search.Reflection.ForcedUnique
end
