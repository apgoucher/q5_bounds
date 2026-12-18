import Q5Bounds.Q5.Lower.Frontend.CodeJointLocalRow
import Q5Bounds.Q5.Lower.Frontend.CodeJointRowTests
import Q5Bounds.Q5.Lower.Frontend.CodeDecoderLookupFilter

/-! # The prepared site with the eleven decoder tests already supplied -/
noncomputable section
namespace Q5Bounds.Frontend.SetProof.Search.Reflection.Operation.Forward.Joint.Lookup
open Q5Bounds.Q5.Lower
open LaverWA0 VonNeumannArithmetic
open CodeInduction
open Force Decide
open GraphKit (depth_rename depth_ex)
open GraphKit (depth)
open SetArithmetic (rename)

variable {Ω : List (HF.Formula 1)}

def inserted (Ω : List (HF.Formula 1)) := Mono.augment (DecoderLookup.augment Ω)

abbrev baseList (Ω : List (HF.Formula 1)) := Symmetry.Image.context (inserted Ω)

abbrev target (Ω : List (HF.Formula 1)) := Joint.theoryAt (baseList Ω)

theorem supplied (Ω : List (HF.Formula 1)) :
    DecoderLookup.Supplied (Joint.augment (baseList Ω)) := by
  intro p hp
  exact .tail _ (.tail _ (.tail _ (.tail _ (DecoderLookup.supplied Ω p hp))))

theorem arithmeticDepth (u : HF.Formula 1) (i : u ∈ Mono.inputs) : depth u ≤ 2^246 := by
  obtain ⟨p,j,rfl⟩ := List.mem_map.mp i
  rcases List.mem_cons.mp j with rfl | j
  · have e := Mono.Extra.depthSeparation Mono.test
    rw [Order.closed,depth_rename] at e
    change depth (closedAtInput (RawSeparate.sepF Mono.test)) ≤ _
    rw [closedAtInput,depth_rename,e]
    have h : depth Mono.test ≤ 210 := DecoderArithmetic.Monotone.small
    omega
  exact DecoderArithmetic.Commutative.rowDepth 1 _ (List.mem_map_of_mem
    (f:=Order.closed 1) j : Order.closed 1 p ∈ Row.Rejection.arithmeticLaws.map (Order.closed 1))

structure Plan (Ω : List (HF.Formula 1)) where
  Δ : List (HF.Formula 1)
  G : HF.Formula 1
  R : HF.Formula 6
  stages : Prepared.Stages (DecoderLookup.inputs ++ Mono.inputs ++ Δ) G
  small : depth R ≤ 2^252
  choose : Pf (Line.acceptable :: target Ω) (Prepared.chosen R) (2^253-2048)
  sizes : ∀ u ∈ Δ, depth u ≤ 2^246
  facts : ∀ u ∈ Δ, Pf (Prepared.localAt (target Ω) R)
    (tr Prepared.location 0 Prepared.checkSlots u) Force.floorHeight

theorem Plan.complete (p : Plan Ω) (o : Orders (Joint.augment (baseList Ω))) :
    Nonempty (SitePlan (target Ω)) := by
  refine ⟨⟨DecoderLookup.inputs ++ Mono.inputs ++ p.Δ,p.G,p.R,p.stages,p.small,p.choose,?_,?_⟩⟩
  · intro u h
    rcases List.mem_append.mp h with i | i
    · rcases List.mem_append.mp i with h | h
      · exact (DecoderLookup.inputsSmall h).trans (by decide)
      exact arithmeticDepth u h
    exact p.sizes u i
  · intro u h
    rcases List.mem_append.mp h with i | i
    · rcases List.mem_append.mp i with h | h
      · exact DecoderLookup.facts o (supplied Ω) p.small u h
      exact pad (o.arithmeticAt (.tail _ List.mem_cons_self) p.small u h) (by decide)
    exact p.facts u i

theorem arithmetic (a : Row.Rejection.TestsFor Mono.laws) :
    Row.Input.Remaining Mono.rowTheory := by
  have e : Row.Rejection.rowOf Mono.laws = Mono.rowTheory :=
    congrArg (List.cons (Order.closed 5 DecoderArithmetic.Monotone.separation))
      Row.Rejection.oldTable
  rw [← e]
  exact a.remaining

theorem prepared (i : Nonempty (Plan Ω)) (o : Orders (Joint.augment (baseList Ω)))
    (t : Row.Rejection.TestsFor Mono.laws) :
    SetupProofs (withCollection (base (full (Joint.augment (baseList Ω))))) Mono.rowTheory := by
  obtain ⟨p⟩ := i
  exact Mono.assembleImageRow (p.complete o) o (arithmetic t)

end Q5Bounds.Frontend.SetProof.Search.Reflection.Operation.Forward.Joint.Lookup
end
