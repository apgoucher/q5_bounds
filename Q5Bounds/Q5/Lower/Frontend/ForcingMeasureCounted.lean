import Q5Bounds.Q5.Lower.Frontend.ForcingMeasureAssemble
import Q5Bounds.Q5.Lower.Frontend.ForcingMeasureComplete

/-! # From the indexed slice and an independent normality proof to the rank

The extra tests for normality precede the common inputs and have the
same seven slots U, k, l, M, D, trace and seed.
-/
noncomputable section
namespace Q5Bounds.Frontend.SetProof.Measure.Seed
open Q5Bounds.Q5.Lower
open LaverWA0 VonNeumannArithmetic
open Superhuge (uncountableCardinal complete normal)
open Two (domain)
open GraphKit (depth)
open SetArithmetic (rename)
open CodeInduction

def cardInputs : List (HF.Formula 7) :=
  [.mem 1 2, uncountableCardinal 1, uncountableCardinal 2, domain 4 1 2]

def counted (Φ : List (HF.Formula 7)) :=
  Φ ++ (intersection 1 3 4 5 6 :: ((cardInputs ++ cutInputs) ++ laws 3 4 5 6 2))

theorem countedHas (Φ : List (HF.Formula 7)) : Has (counted Φ) 3 4 5 6 2 :=
  ⟨fun _ i => List.mem_append_right _ (.tail _ (List.mem_append_right _ i))⟩

theorem countedComplete (Φ : List (HF.Formula 7)) :
    Pr (counted Φ) (complete 3 1) 1024 :=
  (countedHas Φ).complete (take (List.mem_append_right _ List.mem_cons_self))

private theorem cardIn {v : HF.Formula 7} (i : v ∈ cardInputs) : v ∈ pairInputs :=
  List.mem_append_left [complete 3 1, normal 3 2] i

theorem countedDepth (Φ : List (HF.Formula 7))
    (sm : ∀ v ∈ Φ, depth v ≤ 512) : ∀ v ∈ counted Φ, depth v ≤ 512 := by
  intro v i
  rcases List.mem_append.mp i with h | h
  · exact sm v h
  rcases List.mem_cons.mp h with rfl | h
  · exact intersectionDepth ..
  apply traceDepth
  rcases List.mem_append.mp h with b | b
  · apply List.mem_append_left
    rcases List.mem_append.mp b with y | y
    · exact List.mem_append_left _ (cardIn y)
    exact List.mem_append_right _ y
  exact List.mem_append_right _ b

private theorem fromCounted (Φ : List (HF.Formula 7)) :
    ∀ v ∈ traceInputs, v ∈ complete 3 1 :: normal 3 2 :: counted Φ := by
  intro v i
  have main : ∀ v ∈ (cardInputs ++ cutInputs) ++ laws 3 4 5 6 2,
      v ∈ complete 3 1 :: normal 3 2 :: counted Φ :=
    fun _ j => .tail _ (.tail _ (List.mem_append_right _ (.tail _ j)))
  rcases List.mem_append.mp i with h | h
  · rcases List.mem_append.mp h with y | y
    · change v ∈ cardInputs ++ [complete 3 1, normal 3 2] at y
      rcases List.mem_append.mp y with b | b
      · exact main v (List.mem_append_left _ (List.mem_append_left _ b))
      exact List.mem_append_left (counted Φ) b
    exact main v (List.mem_append_left _ (List.mem_append_right _ y))
  exact main v (List.mem_append_right _ h)

/-- The last two measure clauses are proved separately, and each is cut
once into the ambient pair argument before forcing. -/
theorem countedAssembly (Φ : List (HF.Formula 7))
    (normality : Pr (counted Φ) (normal 3 2) 1024) :
    Pr (counted Φ) (conclusion 0) 1028 := by
  have c := (countedComplete Φ).weaken (Θ:=normal 3 2 :: counted Φ) (fun _ j => .tail _ j)
  have a := c.cut (assemble.weaken (fromCounted Φ))
  exact (normality.cut a).enlarge (by decide +kernel) (by decide)

end Q5Bounds.Frontend.SetProof.Measure.Seed
end
