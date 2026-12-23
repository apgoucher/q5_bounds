import Q5Bounds.Q5.Lower.Frontend.ForcingMeasureFilter
import Q5Bounds.Q5.Lower.Frontend.ForcingMeasureReflection

/-! # From bounded trace, cardinal and reflection inputs to the rank sentence

The arguments are U, the two checked ordinals, the measure, its domain,
the trace and the seed. The trace and domain are shared by all hypotheses.
-/
noncomputable section
namespace Q5Bounds.Frontend.SetProof.Measure.Seed
open Q5Bounds.Q5.Lower
open LaverWA0 VonNeumannArithmetic
open Superhuge (uncountableCardinal ultrafilter fine complete normal)
open Two (domain)
open SetArithmetic (rename)
open GraphKit (depth)
open CodeInduction
open private Line.rename_ex from Q5Bounds.Q5.Lower.Frontend.CodeLineTheory

def pairInputs : List (HF.Formula 7) :=
  [.mem 1 2, uncountableCardinal 1, uncountableCardinal 2, domain 4 1 2,
    complete 3 1, normal 3 2]

def cutInputs : List (HF.Formula 7) := [cut 0 1, low 0 1, down 0, first 1 2, next 1 2]

def traceInputs : List (HF.Formula 7) := (pairInputs ++ cutInputs) ++ laws 3 4 5 6 2

theorem traceDepth : ∀ v ∈ traceInputs, depth v ≤ 512 := by
  intro v hv
  rcases List.mem_append.mp hv with h | h
  · have t : ∀ u ∈ pairInputs ++ cutInputs, depth u ≤ 512 := by
      simp only [pairInputs,cutInputs,List.cons_append,List.nil_append,List.forall_mem_cons,
        List.not_mem_nil,IsEmpty.forall_iff,implies_true,and_true]
      decide +kernel
    exact t _ h
  exact smallLaws 3 4 5 6 2 v h

private theorem fromPair {v : HF.Formula 7} (i : v ∈ pairInputs) : Pr traceInputs v 0 :=
  take (List.mem_append_left _ (List.mem_append_left _ i))

private def block : HF.Formula 9 :=
  andF (domain 1 3 4) (andF (ultrafilter 0 1)
    (andF (fine 0 4) (andF (complete 0 3) (normal 0 4))))

private theorem measureBlock : Pr traceInputs (ex (ex block)) 528 := by
  have a : Has traceInputs 3 4 5 6 2 := ⟨fun _ i => List.mem_append_right _ i⟩
  have d : Pr traceInputs (domain 4 1 2) 0 :=
    fromPair (.tail _ (.tail _ (.tail _ List.mem_cons_self)))
  have c : Pr traceInputs (complete 3 1) 0 :=
    fromPair (.tail _ (.tail _ (.tail _ (.tail _ List.mem_cons_self))))
  have n : Pr traceInputs (normal 3 2) 0 :=
    fromPair (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ List.mem_cons_self)))))
  have both := c.andI n (by decide +kernel)
  have rest := a.cones.andI both (by decide +kernel)
  have body := d.andI (a.filter.andI rest (by decide +kernel)) (by decide +kernel)
  refine Deriv.exI 4 ?_ (by decide +kernel)
  rw [Line.rename_ex]
  refine Deriv.exI 3 ?_ (by decide +kernel)
  exact body

theorem huge : Pr traceInputs (big 1 2) 600 := by
  have lt : Pr traceInputs (.mem 1 2) 0 := fromPair List.mem_cons_self
  have k : Pr traceInputs (uncountableCardinal 1) 0 :=
    fromPair (.tail _ List.mem_cons_self)
  have l : Pr traceInputs (uncountableCardinal 2) 0 :=
    fromPair (.tail _ (.tail _ List.mem_cons_self))
  have h := l.andI measureBlock (by decide +kernel)
  exact lt.andI (k.andI h (by decide +kernel)) (by decide +kernel)

/-- Only the seven named parameters are needed, even for internal (nonstandard)
ordinals. The large pair is proved before introducing the two reflected ordinals. -/
theorem assemble : Pr traceInputs (conclusion 0) 601 := by
  let Γ := big (1 : Fin 7) 2 :: traceInputs
  have a : Ready Γ 0 1 2 := by
    intro z hz
    rcases List.mem_cons.mp hz with rfl | h
    · exact .tail _ (List.mem_append_left _ (List.mem_append_left _ List.mem_cons_self))
    rcases List.mem_cons.mp h with rfl | i
    · exact List.mem_cons_self
    exact .tail _ (List.mem_append_left _ (List.mem_append_right _ (show z ∈ cutInputs from i)))
  exact (huge.cut (reflect a)).enlarge (by decide +kernel) (by decide)

end Q5Bounds.Frontend.SetProof.Measure.Seed
end
