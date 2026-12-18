import Q5Bounds.Q5.Lower.Frontend.CodeCheckSeparationMap

/-! # Closed Separation deductions for the check graph -/
noncomputable section
namespace Q5Bounds.Frontend.SetProof.Decide.CheckSeparation
open Q5Bounds.Q5.Lower
open LaverWA0 VonNeumannArithmetic
open CodeInduction
open SetArithmetic (rename two three)
open GraphKit (depth depth_and depth_ex depth_rename)
open Force (Pf K checkAt)
variable {n m d e : Nat} {Γ : List (HF.Formula n)} {Δ : List (HF.Formula m)}
  {A B C H x : Fin n} {f : Fin n → Fin m} {Ω : List (HF.Formula 1)}

open Source (Deduction)
open Source.Forcing.Realize.Critical.Local.Vacant (closedAtSetup)
open CodeInduction.ForcedFinish (start)
open Atoms.Equation (Closed)

theorem atSetup (k : Filter) : Deduction start (Line.read (sentence k) Fin.elim0) K 16323 :=
  closedAtSetup (p:=sentence k) (RawSeparate.sepGround (P:=predicate k)
    ((testDepth ..).trans (by decide)))

structure Inputs (Ω : List (HF.Formula 1)) : Prop where
  domain : closedAtInput (sentence .domain) ∈ Ω
  values : closedAtInput (sentence .values) ∈ Ω
  graph : closedAtInput (sentence .graph) ∈ Ω
  tags : closedAtInput (sentence .tags) ∈ Ω

theorem Inputs.lift {Ξ : List (HF.Formula 1)} (a : Inputs Ω)
    (i : ∀ {q}, q ∈ Ω → q ∈ Ξ) : Inputs Ξ :=
  ⟨i a.domain,i a.values,i a.graph,i a.tags⟩

theorem Inputs.domainAt (a : Inputs Ω) (h : Closed Γ Ω) (W L : Fin n) :
    Pf Γ (separate .domain W W L) 10 :=
  special h a.domain W W L

theorem Inputs.valuesAt (a : Inputs Ω) (h : Closed Γ Ω) (L W : Fin n) :
    Pf Γ (separate .values L W W) 10 :=
  special h a.values L W W

theorem Inputs.graphAt (a : Inputs Ω) (h : Closed Γ Ω) (M W L : Fin n) :
    Pf Γ (separate .graph M W L) 10 :=
  special h a.graph M W L

theorem Inputs.tagsAt (a : Inputs Ω) (h : Closed Γ Ω) (L S : Fin n) :
    Pf Γ (separate .tags L S S) 10 :=
  special h a.tags L S S

end Q5Bounds.Frontend.SetProof.Decide.CheckSeparation

namespace Q5Bounds.Frontend.SetProof
open LaverWA0
open Decide.CheckSeparation (sentence Inputs)

def withCheckSeparation (Ω : List (HF.Formula 1)) :=
  closedAtInput (sentence .domain) :: closedAtInput (sentence .values) ::
    closedAtInput (sentence .graph) :: closedAtInput (sentence .tags) :: Ω

variable {Ω : List (HF.Formula 1)}

theorem Background.withCheckSeparation (h : Background Ω) :
    Background (SetProof.withCheckSeparation Ω) := by
  have u := h.consClosed (Decide.CheckSeparation.atSetup .tags) le_rfl (by decide)
  have g := u.consClosed (Decide.CheckSeparation.atSetup .graph) le_rfl (by decide)
  have s := g.consClosed (Decide.CheckSeparation.atSetup .values) le_rfl (by decide)
  exact s.consClosed (Decide.CheckSeparation.atSetup .domain) le_rfl (by decide)

theorem checkSeparationKept {q : HF.Formula 1} (h : q ∈ Ω) :
    q ∈ withCheckSeparation Ω :=
  .tail _ (.tail _ (.tail _ (.tail _ h)))

theorem checkSeparationInputs (Ω : List (HF.Formula 1)) :
    Inputs (withCheckSeparation Ω) :=
  ⟨.head _,.tail _ (.head _),.tail _ (.tail _ (.head _)),.tail _ (.tail _ (.tail _ (.head _)))⟩

end Q5Bounds.Frontend.SetProof
end
