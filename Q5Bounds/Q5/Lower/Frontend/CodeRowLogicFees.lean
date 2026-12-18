import Q5Bounds.Q5.Lower.Frontend.CodeRowLogicStage

/-! # Carrying additional registered Separation tests through the scanner -/
noncomputable section
namespace Q5Bounds.Frontend.SetProof.Row.Rejection.Probe.Logic
open Q5Bounds.Q5.Lower
open LaverWA0 VonNeumannArithmetic
open YesMetaZFC.Logic FirstOrder
open CodeInduction
open Source.Forcing.Arithmetic.Test (numeralF)
open MatrixEval (P E)
open MatrixEval.RejectPath (Pattern)
open MP.Witness.Reach (Base)
open Strong (Pf get extra carry pad ap)
open Trail (Fits Stage)
open SetArithmetic (rename)
open GraphKit (depth depth_and)
open Item1SchemaChallenge (sig)
open private Line.rename_num from Q5Bounds.Q5.Lower.Frontend.CodeLineTheory
variable {n m d e i j : Nat} {Γ : List (HF.Formula n)} {B : SortContext sig}
    {s : Stage B m} {f : Fin m → Fin n} {U k : Fin n}
    {p q : HF.Formula n}

open Search.Reflection.Operation.Forward.Joint.Mono (whereIncl)
open private Input.liftClosed from Q5Bounds.Q5.Lower.Frontend.CodeRowInputStep
variable {ps : List (HF.Formula 5)}
open Search.Reflection.Operation.Forward.Joint (adjoinF)
abbrev laws (ps : List (HF.Formula 5)) := adjoinF :: (ps.map RawSeparate.sepF ++ lookupLaws)

structure Paid (Γ : List (HF.Formula n)) (ps : List (HF.Formula 5)) : Prop where
  adjoin : Order.closed n adjoinF ∈ Γ
  tests : ∀ p ∈ ps, Order.closed n (RawSeparate.sepF p) ∈ Γ

theorem Paid.map {Δ : List (HF.Formula m)} {g : Fin n → Fin m}
    (h : Paid Γ ps) (i : Force.extend g Γ Δ) : Paid Δ ps :=
  ⟨DecoderArithmetic.Values.closedMap i h.adjoin,
    fun p hp => DecoderArithmetic.Values.closedMap i (h.tests p hp)⟩

theorem closedAt {A : List (HF.Formula 0)} {p : HF.Formula 0} (hp : p ∈ A) :
    Order.closed 17 p ∈ tableOf A := by
  have h := Input.openedAt (rowOf A) _ (List.mem_map_of_mem hp)
  rw [Input.liftClosed] at h
  have g := Recognize.into (Row.opened (rowOf A)) 7 Recognize.fields _ h
  rw [Input.liftClosed] at g
  exact g

theorem paidAt (ps : List (HF.Formula 5)) : Paid (tableOf (laws ps)) ps :=
  ⟨closedAt List.mem_cons_self,fun _ hp => closedAt (.tail _
    (List.mem_append_left lookupLaws (List.mem_map_of_mem (f:=RawSeparate.sepF) hp)))⟩

theorem retains {ps : List (HF.Formula 5)} :
    ∀ p ∈ tableOf lookupLaws, p ∈ tableOf (laws ps) := by
  apply whereIncl
  intro p hp
  obtain ⟨x,l,rfl⟩ := List.mem_map.mp hp
  exact List.mem_map_of_mem (.tail _ (List.mem_append_right _ l))

end Q5Bounds.Frontend.SetProof.Row.Rejection.Probe.Logic
end
