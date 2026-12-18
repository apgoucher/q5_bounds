import Q5Bounds.Q5.Lower.Frontend.CodeSiteSeed
import Q5Bounds.Q5.Lower.Frontend.CodeDecoderExchangeClosed

/-! # Arithmetic available while reading a proof code

Re-index the closed arithmetic laws from the five-variable verifier row
into the one-variable parsing context. The parser's extra seed supplies
the inductive set that was provided by the rank in the verifier row. -/
noncomputable section
namespace Q5Bounds.Frontend.SetProof.Prepared.Parse
open Q5Bounds.Q5.Lower
open LaverWA0 VonNeumannArithmetic
open CodeInduction DecoderArithmetic
open Row
open Row.Rejection (rowOf)
open Row.MP.Witness.Reach (Base)
open Search.Reflection.Operation.Forward
open private Row.Input.liftClosed from Q5Bounds.Q5.Lower.Frontend.CodeRowInputStep

private theorem ofClosed {Γ : List (HF.Formula 1)}
    (cl : ∀ p ∈ NumberSetup.seed :: MP.laws, Order.closed 1 p ∈ Γ) :
    Base Γ ∧ Unpair.Ground.Facts Γ := by
  have i : ∀ p ∈ Commutative.rowTheory 5, p ∈ rowOf MP.laws :=
    fun _ j => .tail _ (.tail _ j)
  have j : ∀ p ∈ Input.arithmetic 5, p ∈ rowOf MP.laws :=
    fun _ h => i _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ h)))))))
  obtain ⟨_,sep,_,C⟩ := Input.rowData j
  have e : Force.extend (fun _ => 0) (Input.augmented (rowOf MP.laws)) Γ := by
    intro p h
    change p ∈ (NumberSetup.seed :: MP.laws).map (Order.closed 5) at h
    obtain ⟨u,a,rfl⟩ := List.mem_map.mp h
    rw [Row.Input.liftClosed]
    exact cl u a
  have B := (Commutative.rowFacts i).map e
  have u : ∀ p ∈ Input.exchangeTheory 5, p ∈ rowOf MP.laws :=
    fun _ h => i _ (.tail _ (.tail _ h))
  have prod : Unpair.LeftProof.Ind (Input.augmented (rowOf MP.laws)) :=
    .tail _ (u _ (.tail _ (.tail _ List.mem_cons_self)))
  have exch : Unpair.Interchange.Ind (Input.augmented (rowOf MP.laws)) :=
    .tail _ (u _ List.mem_cons_self)
  exact ⟨⟨B,cl⟩, B.data, C.map e, B.compare, Values.closedMap e prod, B.addInd,
    Values.closedMap e exch, Values.closedMap e (.tail _ sep)⟩

theorem basis {Λ : List (HF.Formula 1)} (inc : ∀ u ∈ extras, u ∈ Λ) :
    Base (DecoderLookup.inputs ++ Joint.Mono.inputs ++ Λ) ∧
    Unpair.Ground.Facts (DecoderLookup.inputs ++ Joint.Mono.inputs ++ Λ) := by
  apply ofClosed
  intro p hp
  rcases List.mem_cons.mp hp with rfl | hp
  · exact List.mem_append_right _ (inc _ List.mem_cons_self)
  change p ∈ RawSeparate.sepF DecoderLookup.mpTest :: Joint.Mono.laws at hp
  rcases List.mem_cons.mp hp with rfl | hp
  · exact List.mem_append_right _ (inc _ (.tail _ List.mem_cons_self))
  exact List.mem_append_left _ (List.mem_append_right _ (List.mem_map_of_mem
    (f:=closedAtInput) hp))

end Q5Bounds.Frontend.SetProof.Prepared.Parse
end
