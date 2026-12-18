import Q5Bounds.Q5.Lower.Frontend.CodeHeadTotal

/-! # Construct the transition relation and obtain its sequence -/
noncomputable section
namespace Q5Bounds.Frontend.SetProof.HeadForcing
open Q5Bounds.Q5.Lower
open LaverWA0 VonNeumannArithmetic
open CodeInduction CodeInduction.ForcedFinish
open SetArithmetic (rename two three)
open GraphKit (depth depth_and depth_ex depth_rename)
open Force (Pf K Site get pad ap carry comp checkAt edge carryEdge carryValid)
open Atoms.EqLogic (active eqAt memAt carryActive carryEq)
open Foundation (carryMem)
open Order.Compose (Hit Goal done)
open private Line.rename_and Line.rename_ex Line.rename_comp
  from Q5Bounds.Q5.Lower.Frontend.CodeLineTheory
variable {n m d e : Nat} {Γ : List (HF.Formula n)} {Δ : List (HF.Formula m)}
  {w : Site n} {f : Fin n → Fin m} {Ω : List (HF.Formula 1)}
  {C D p q r t B s y x h a v b U J H z : Fin n} {Q : HF.Formula n}

open GraphCollect.Assemble.Gap.Early.Index.DC.First
open Q5Bounds.Choice (seqFormula dcFormula solution)
open private Q5Bounds.Choice.total from Q5Bounds.Choice.Dependent

namespace Dependent
variable {R X κ u i : Fin n} {l l' k : Nat} {σ : Fin k → Fin n}
local notation "F" => GraphCollect.Assemble.Gap.Early.Index.DC.First.tr

open Search.Reflection.Operation.Forward.Joint.Lookup.Listing.BoundedName (Table Test withTable)

/-- Separate the tagged transition relation and prove its totality at
the head. The step deduction sees the actual separated table. The
solution law refers to that same table at the chosen refinement. -/
theorem withSequence {rules : List GroundRules.Rule} {P : Test k}
    (ready : GroundRules.Ready Γ rules) (paid : P.rule ∈ rules) (args : Fin k → Fin n)
    (bound X : Fin n) (A : Foundation.Data Γ w) (o : Force.Preorder Γ w)
    (vp : Pf Γ (Force.valid w p) 512)
    (dc : Pf Γ (dcAt w.carrier w.order p κ) d)
    (nonempty : Pf Γ (F p w.carrier w.order (three X X κ) nonemptyF) e)
    (steps : ∀ {m} {Δ : List (HF.Formula m)} {f : Fin n → Fin m}, Force.extend f Γ Δ →
      ∀ R, Table Δ P (f ∘ args) (f bound) R → Steps Δ (w.map f) (f p) (f κ) (f X) R l)
    (go : ∀ {m} {Δ : List (HF.Formula m)} {f : Fin n → Fin m}, Force.extend f Γ Δ →
      ∀ q R y, Pf Δ (Force.valid (w.map f) q) 0 → Pf Δ (edge (w.map f) q (f p)) 0 →
        Table Δ P (f ∘ args) (f bound) R →
        Pf Δ (Run (w.map f) q (f κ) (f X) R y) 0 → Pf Δ .bot l') :
    Pf Γ .bot (max (max d e) (max (max l (2^245)) l') + 4360) := by
  refine pad (withTable (d:=max (max d e) (max (max l (2^245)) l')+4264)
    ready paid args bound ?_) (by omega)
  intro m Δ f i R table
  have ne := carryAt i nonempty
  have dc' := carryAt i (show Pf Γ (F p w.carrier w.order (fun _ => κ) dcFormula) d from dc)
  have dc'' : Pf Δ (dcAt (f w.carrier) (f w.order) (f p) (f κ)) d := dc'
  have tot := totalAt (A.map i) (o.map i) (steps i R table)
  refine pad (withRun (l':=l') (R:=R) (X:=f X) (o.map i) (carryValid i vp) dc'' ne tot ?_) (by omega)
  intro b Ξ g j q y vq qp law
  exact go (comp i j) q (g R) y vq qp (table.map j) law

end Dependent
end Q5Bounds.Frontend.SetProof.HeadForcing
end
