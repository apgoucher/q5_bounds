import Q5Bounds.Q5.Lower.Frontend.CodeDecoderLookupTests
import Q5Bounds.Q5.Lower.Frontend.CodeJointLocal

/-! # Decoder Separation at the chosen input site

The list added to the ambient background consists of the ground
filter instances. The internal background consists of the original
five-variable Separation instances. Each forced instance is obtained
by specializing the uniform offer to the condition in the bearing. -/
noncomputable section
namespace Q5Bounds.Frontend.SetProof.DecoderLookup
open Q5Bounds.Q5.Lower
open LaverWA0 VonNeumannArithmetic
open CodeInduction
open GraphKit (depth depth_and depth_ex depth_rename)
open SetArithmetic (rename two three)

open Force
open Search.Reflection.Operation Search.Reflection.Operation.Forward
variable {Ω : List (HF.Formula 1)} {P : HF.Formula 5} {R : HF.Formula 6}

def inputs := laws.map closedAtInput

theorem inputsSmall {u : HF.Formula 1} (i : u ∈ inputs) : depth u ≤ 225 := by
  obtain ⟨p,k,rfl⟩ := List.mem_map.mp i
  exact (depth_rename ..).le.trans (lawsSmall k)

theorem direct (b : Background Ω) : Background (inputs ++ Ω) := by
  intro u i
  rcases List.mem_append.mp i with h | h
  · obtain ⟨p,hp,rfl⟩ := List.mem_map.mp h
    obtain ⟨p,k,rfl⟩ := List.mem_map.mp hp
    have d := PathSeparate.sepAtSetup p (by decide) ((small k).trans (by decide))
    exact b.consClosed d (by decide) (by decide) _ List.mem_cons_self
  · exact b u h

theorem filterDepth (i : P ∈ tests) : depth (Joint.Filter.body P) ≤ 943 :=
  (Joint.Filter.testDepth P _ _ _ _).trans
    (Nat.add_le_add_left (Nat.mul_le_mul_left 4 (small i)) 107)

def augment (Ω : List (HF.Formula 1)) := Joint.Mono.Extra.install tests Ω

theorem background (b : Background Ω) : Background (augment Ω) :=
  Joint.Mono.Extra.background (fun _ k => (small k).trans (by decide)) b

def Supplied (Ω : List (HF.Formula 1)) : Prop :=
  ∀ P ∈ tests, closedAtInput (Joint.Filter.law P) ∈ Ω

theorem supplied (Ω : List (HF.Formula 1)) : Supplied (augment Ω) :=
  fun _ h => List.mem_append_left _
    (List.mem_map_of_mem (f:=fun P => closedAtInput (Joint.Filter.law P)) h)

theorem Supplied.mono {Λ : List (HF.Formula 1)} (h : Supplied Ω)
    (i : ∀ u ∈ Ω, u ∈ Λ) : Supplied Λ := fun P k => i _ (h P k)

/-- Specialize at the condition and slots of SitePlan.facts. -/
theorem facts (r : Joint.Orders Ω) (h : Supplied Ω) (sm : depth R ≤ 2^252) :
    ∀ u ∈ inputs, Pf (Prepared.localAt (theory (Joint.full Ω)) R)
      (tr Prepared.location 0 Prepared.checkSlots u) floorHeight := by
  intro u hu
  rw [inputs,laws,List.map_map] at hu
  exact (r.localFacts (fun _ k => (small k).trans (by decide)) h sm u hu).2

end Q5Bounds.Frontend.SetProof.DecoderLookup
end
