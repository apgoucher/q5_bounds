import Q5Bounds.Q5.Lower.Frontend.CodeJointCombine
import Q5Bounds.Q5.Lower.Frontend.CodeJointAdjoin
import Q5Bounds.Q5.Lower.Frontend.CodeJointClose
import Q5Bounds.Q5.Lower.Frontend.CodeJointFilterSupply
import Q5Bounds.Q5.Lower.Frontend.CodeRowExchange

/-! # The precise Separation instances for the decoder

Use the first predicate for graph update. The other ten tests are
instantiated at the same progress site and the same condition.
Ordinary Pairing and both interchange inductions are obtained here. -/
noncomputable section
namespace Q5Bounds.Frontend.SetProof.Search.Reflection.Operation.Forward.Joint.Filter
open Q5Bounds.Q5.Lower
open LaverWA0 VonNeumannArithmetic
open CodeInduction
open Force
open GraphKit (depth depth_rename)
open SetArithmetic (rename)
variable {Ω : List (HF.Formula 1)} {P : HF.Formula 5}

abbrev context (Ω : List (HF.Formula 1)) := prepared (augment Ω)

def Ready (Ω : List (HF.Formula 1)) : Prop :=
  ∀ P ∈ tests, Select.Offers (site (context Ω)) progressSite P

theorem Ready.atSite (r : Ready Ω) (h : P ∈ tests) :
    AtEach (site (context Ω)) progressSite (RawSeparate.sepF P) (60*T) :=
  Select.Offers.separate (r _ h) (checks (context Ω)).data (setupNumbers (checks (context Ω))).closed
    ((bounds h).trans (by decide))

theorem Ready.fixed (r : Ready Ω) : Fixed (site (context Ω)) progressSite :=
  Joint.fixed (Joint.combine (adjoinAt (context Ω)) (r.atSite List.mem_cons_self))

theorem lists : Row.Input.exchangeSeparations =
    ([lift (DecoderArithmetic.Unpair.Interchange.point 1 0),
      lift (DecoderArithmetic.Unpair.LeftProof.addPoint 1 0)] ++ rowTests).map RawSeparate.sepF := rfl

theorem Ready.separated (r : Ready Ω) : Row.Input.ExchangeSeparated (context Ω) := by
  let Δ := Prepare.site :: Row.Input.contextAt (context Ω)
  have i : Force.extend id (site (context Ω)) Δ := by
    apply Atoms.EqLogic.keep
    intro u hu
    rcases List.mem_cons.mp hu with rfl | b
    · exact List.mem_cons_self
    · exact .tail _ (List.mem_append_right _ b)
  obtain ⟨a,v,_⟩ := progressData (Operation.theory (context Ω))
  have v' : Pf Δ (Force.valid progressSite 0) T := Order.extra _ v
  intro q k
  rw [lists] at k
  obtain ⟨u,j,rfl⟩ := List.mem_map.mp k
  have t : u ∈ tests := by
    simp only [tests,List.cons_append,List.nil_append,List.mem_cons] at j ⊢
    tauto
  have z : Pf Δ (tr progressSite 0 Fin.elim0 (RawSeparate.sepF u)) (60*T) := r.atSite t i v'
  exact pad (z.inlineProof a) (by decide)

end Q5Bounds.Frontend.SetProof.Search.Reflection.Operation.Forward.Joint.Filter
end
