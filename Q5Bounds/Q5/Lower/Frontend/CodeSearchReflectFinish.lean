import Q5Bounds.Q5.Lower.Frontend.CodeSearchReflectOpen
import Q5Bounds.Q5.Lower.Frontend.CodeSearchReflectFormula

/-! # Two derived reflection sentences and their raw price -/
noncomputable section
namespace Q5Bounds.Frontend.SetProof.Search.Reflection
open Q5Bounds.Q5.Lower
open LaverWA0 VonNeumannArithmetic
open CodeInduction
open GraphKit (depth depth_rename depth_and depth_ex)
open Force
open SetArithmetic (rename two three)
open private Line.rename_and Line.rename_ex Line.rename_comp Line.rename_number
  from Q5Bounds.Q5.Lower.Frontend.CodeLineTheory
open private Line.Ground.depth_bound from Q5Bounds.Q5.Lower.Frontend.CodeLineGround
variable {n m r d e : Nat} {Γ : List (HF.Formula n)} {Δ : List (HF.Formula m)}
    {w : Site n} {f : Fin n → Fin m} {σ τ : Fin r → Fin n}
    {x y p q t z : Fin n} {a b : HF.Formula r} {u : HF.Formula (r+1)}
    {P Q : HF.Formula n}
attribute [local irreducible] Force.tr

open CodeInduction.ForcedFinish
open Source (Deduction)
variable {Ω : List (HF.Formula 1)} {R : MatrixEval.P}

structure Inputs (Ω : List (HF.Formula 1)) : Prop where
  site : SiteInfo Ω
  decision : DecisionInput Ω
  names : Coverage (atSite Ω) progressSite
  equations : Equations (atSite Ω) progressSite

theorem Inputs.rules (h : Inputs Ω) : SiteRules (atSite Ω) progressSite :=
  ⟨h.site.data.order,h.site.data.congruence,DecisionInput.expand h.decision,h.names⟩

theorem derive (h : Inputs Ω) (z : depth (matrix R) ≤ 2^244) :
    Pf Ω (reflectF R) (2^253) :=
  pad (reflect (numerical h.rules h.equations R) z) (by unfold cost; omega)

theorem check (h : Inputs Ω) : Pf Ω (reflectF MatrixEval.check) (2^253) :=
  derive h (matrixDepth.trans (by decide))

theorem reject (h : Inputs Ω) : Pf Ω (reflectF MatrixEval.reject) (2^253) :=
  derive h ((Nat.le_add_right _ _).trans Prepared.RejectSize.last)

/-- Transport charges the supplied background once, independently of
the number of occurrences of a background formula in the search. -/
theorem raw (h : Inputs Ω) (z : depth (matrix R) ≤ 2^244)
    (data : ∀ u ∈ Ω, Deduction start (Line.read u Link.input) K (2^253)) :
    Deduction start (Line.read (reflectF R) Link.input) K (2^254) := by
  have s : Supply start Link.input Ω K (2^253) :=
    ⟨fun _ => (Deduction.hyp Link.Accept.valid).enlarge (by decide) (by decide),data⟩
  exact ((derive h z).transport le_rfl s).enlarge le_rfl (by decide)

def augment (Ω : List (HF.Formula 1)) :=
  reflectF MatrixEval.check :: reflectF MatrixEval.reject :: Ω

theorem background (h : Inputs Ω)
    (data : ∀ u ∈ Ω, Deduction start (Line.read u Link.input) K (2^253)) :
    Background (augment Ω) := by
  intro u hu
  rcases List.mem_cons.mp hu with rfl | hu
  · exact raw h (matrixDepth.trans (by decide)) data
  rcases List.mem_cons.mp hu with rfl | hu
  · exact raw h ((Nat.le_add_right _ _).trans Prepared.RejectSize.last) data
  exact (data u hu).enlarge le_rfl (by decide)

end Q5Bounds.Frontend.SetProof.Search.Reflection
end
