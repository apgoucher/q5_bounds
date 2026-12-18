import Q5Bounds.Q5.Lower.Frontend.CodeInitialHistoryRegion

/-! # Inserting an unused row at the second stage

The step witnessing validity already bounds the old condition at this
level. Thus a singleton row can be adjoined here using its fresh index
bound, and the union can be used as the new condition directly. -/
noncomputable section
namespace Q5Bounds.Frontend.SetProof.GraphCollect.Assemble.Gap.Early.Index.DC.Exclusion.PathName.Coverage
open Search.Reflection.Operation.Forward.Joint.Lookup.Listing.Power.Recode
open Q5Bounds.Q5.Lower
open LaverWA0 VonNeumannArithmetic
open CodeInduction
open Force (Pf Site)
open GraphKit.Orders (coordinateF inLevelF)
open private Line.rename_comp from Q5Bounds.Q5.Lower.Frontend.CodeLineTheory

variable {n d : Nat} {Γ : List (HF.Formula n)}
  {w : Site n} {b M p σ y : Fin n}

theorem Region.change (Z : Region Γ w b M) :
    Order.closed n Order.Change.law ∈ Γ := by
  obtain ⟨f,e⟩ := Z.table.ground
  have law : Order.Change.law ∈ DC.First.ordList := .tail _ (.head _)
  have a := e _ (List.mem_map_of_mem (f:=Order.closed 7) law)
  rw [Order.closed,Line.rename_comp,show f ∘ (Fin.elim0 : Fin 0 → Fin 7) =
    Fin.elim0 from funext fun i => i.elim0] at a
  exact a

theorem Region.insert (Z : Region Γ w b M)
    (vr : Pf Γ (Force.valid w p) 512)
    (co : Pf Γ (coordinateF σ) 0) (lt : Pf Γ (.mem σ b) 0)
    (iy : Pf Γ (inLevelF y σ) (2^200)) (zero : Pf Γ (ex (empty 0)) 512)
    (go : Common.Insert.Need Γ w M σ p y d) :
    Pf Γ .bot (max d (2^246)+2^241) := by
  apply Common.Insert.fromWindow (θ:=b) _ (Region.diagonal Z vr) (.inl rfl) co lt iy zero go
  refine ⟨Z.lo,Z.env,Z.pair,Z.un,.inl rfl,Z.carrier,?_⟩
  intro _ _ _ _ f _ _ a c
  exact (Z.map f).write a c

end Q5Bounds.Frontend.SetProof.GraphCollect.Assemble.Gap.Early.Index.DC.Exclusion.PathName.Coverage
end
