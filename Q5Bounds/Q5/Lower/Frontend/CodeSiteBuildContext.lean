import Q5Bounds.Q5.Lower.Frontend.CodeSiteBuildSupply
import Q5Bounds.Q5.Lower.Frontend.CodeSiteSeedBase
import Q5Bounds.Q5.Lower.Frontend.CodeHistoryAgreementGround

/-! # Building tables before entering the history context
Recover the arithmetic and Separation assumptions from the same input
list that is available to the subsequent history and tag checks.
-/
noncomputable section
namespace Q5Bounds.Frontend.SetProof.Prepared.Construct
open Q5Bounds.Q5.Lower
open LaverWA0 VonNeumannArithmetic
open CodeInduction
open SetArithmetic (rename)
open GraphKit (depth depth_rename)
open Strong (Pf fit)
open HistoryAgreement (background)
open HistoryAgreement.Graph (Ground)
open Row.MP.Witness.Reach (Base)
open Search.Reflection.Operation.Forward
open private Line.rename_and Line.rename_comp from Q5Bounds.Q5.Lower.Frontend.CodeLineTheory
variable {n : Nat} {Γ : List (HF.Formula n)} {θ : Fin 1 → Fin n} {U : Fin n}
    {Λ : List (HF.Formula 1)}

theorem base (inc : ∀ u ∈ Joint.Lookup.decoderExtras, u ∈ Λ)
    (h : Force.extend θ (background Λ) Γ) : Base Γ :=
  (Parse.basis (Λ:=Λ) (fun u hu => inc u (.tail _ hu))).1.map h

theorem adjunction (inc : ∀ u ∈ Joint.Lookup.decoderExtras, u ∈ Λ)
    (h : Force.extend θ (background Λ) Γ) :
    Order.closed n Joint.adjoinF ∈ Γ :=
  DecoderArithmetic.Values.closedMap h (List.mem_append_right _ (inc _ List.mem_cons_self))

theorem ground (inc : ∀ u ∈ Joint.Lookup.decoderExtras, u ∈ Λ)
    (h : Force.extend θ (background Λ) Γ)
    (u : Pf Γ (rename (fun _ => U) Line.closedF) 96) : Ground Γ U := by
  have a := base inc h
  refine ⟨⟨a.eq,?_,θ,?_⟩,a.facts.data.basis.env,u⟩
  · have d : depth (rename (fun _ => U) Line.closedF) ≤ 950 := by
      rw [depth_rename]; decide +kernel
    rw [Line.closedF,Line.rename_and] at d u
    exact u.left (fit (by omega))
  · exact fun p m => h p (List.mem_append_left _ (List.mem_append_left _ m))

theorem inNumbers (Δ : List (HF.Formula 1)) :
    Force.extend (shiftSlots 1 3) Δ (numbers Δ) :=
  fun _ i => .tail _ (List.mem_map_of_mem (show _ ∈ inputs Δ from .tail _ (.tail _ i)))

theorem inHistory (Δ : List (HF.Formula 1)) (G : HF.Formula 1) :
    Force.extend (shiftSlots 4 3 ∘ shiftSlots 1 3) Δ (history Δ G) :=
  Force.comp (inNumbers Δ) (fun _ i => .tail _ (List.mem_map_of_mem i))

end Q5Bounds.Frontend.SetProof.Prepared.Construct
end
