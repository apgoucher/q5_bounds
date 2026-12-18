import Q5Bounds.Q5.Lower.Frontend.CodeInitialHistoryGeneralize
import Q5Bounds.Q5.Lower.Frontend.CodeInitialHistoryTransfer
import Q5Bounds.Q5.Lower.Frontend.CodeInitialHistoryOld

/-! # Local exclusion from the two transfer statements

The old image is taken using the earlier carrier and order. Its
activity establishes the origin condition used in the new listing.
The inclusion and reply proofs need only be supplied for this name. -/
noncomputable section
namespace Q5Bounds.Frontend.SetProof.GraphCollect.Assemble.Gap.Early.Index.DC.Exclusion.PathName.Enumeration
open Q5Bounds.Q5 Q5Bounds.Q5.Lower
open LaverWA0 VonNeumannArithmetic
open CutoffCompactness ScopeCalculus MoveLive
open CodeInduction
open CodeInduction.Quot
open SetArithmetic (three)
open GraphKit (depth depth_rename)
open GraphKit.Premise (atIndex)
open Force (Site Pf K pad comp carry carryValid checkAt edge)
open GroundRules (Ready Rule)
open Source.Forcing.Realize.Critical
open HeadForcing.Dependent.Transition
open Q5Bounds.Theory (ordinalFormula)
open DC.First (tr)

variable {n m : Nat} {Γ : List (HF.Formula n)} {Δ : List (HF.Formula m)}
  {f : Fin n → Fin m} {Φ : List (HF.Formula 7)}
  {w : Site n} {q η t B Y X F S σ p : Fin n}

  {Ψ : List (HF.Formula 7)}

attribute [local irreducible] Q5Bounds.Choice.SetForcing.Atomic.translate

theorem construct (inc : Inclusion Φ) (moves : Moves Ψ) : Image (allocation Φ Ψ) := by
  intro n Γ α k h aux c ord p t η r x C B T C' B' r' x' q z im low high v qp parts A H valid go
  have s : Scope Γ α p t η r x C B T C' B' r' x' q :=
    ⟨h,aux,c,ord,z,im,low,high,v,qp,parts,A,H,valid⟩
  have j : Force.extend α (Φ ++ Ψ) Γ := fun _ i => k _ (.tail _ i)
  have a : Force.extend α Φ Γ := fun _ i => j _ (List.mem_append_left _ i)
  have b : Force.extend α Ψ Γ := fun _ i => j _ (List.mem_append_right _ i)
  have paid := (GroundRules.ready [Old.test.rule] (Φ ++ Ψ)).map k
  refine pad (Old.withName (d:=2^250+2^247+24) A h paid x (α 0) ?_) (by decide)
  intro m Δ f i Y name
  have st := s.map i
  have reply : Replies Δ ⟨f C',f B',f q⟩ (f q) (f η) Y (f r') :=
    moves (comp b i) st name
  exact reply.finish (go.map i) st.later (pad st.there (by decide))
    (inc (comp a i) st name) (name.certifies st.later)

end Q5Bounds.Frontend.SetProof.GraphCollect.Assemble.Gap.Early.Index.DC.Exclusion.PathName.Enumeration
end
