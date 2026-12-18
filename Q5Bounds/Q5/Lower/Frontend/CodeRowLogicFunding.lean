import Q5Bounds.Q5.Lower.Frontend.CodeRowUnarySubstCode
import Q5Bounds.Q5.Lower.Frontend.CodeRowLogicVacTest
import Q5Bounds.Q5.Lower.Frontend.CodeRowUnaryCode
import Q5Bounds.Q5.Lower.Frontend.CodeRowLogicMultiple
import Q5Bounds.Q5.Lower.Frontend.CodeRowLogicSpecialStage
import Q5Bounds.Q5.Lower.Frontend.CodeRowLogicReflCode
import Q5Bounds.Q5.Lower.Frontend.CodeRowLogicFees
import Q5Bounds.Q5.Lower.Frontend.CodeRowShiftEarly

/-! # Paying for term induction in the same decoder row

The site books the eleven common lookup tests first. The scanner uses
them as a suffix so that adding a new test preserves every previous
derivation by weakening.
-/
noncomputable section
namespace Q5Bounds.Frontend.SetProof.Row.Rejection
open Q5Bounds.Q5.Lower
open LaverWA0
open Search.Reflection.Operation.Forward.Joint
open Children (D)

open Probe.Logic.Special.Alignment (code codeSize)

def additional : List (HF.Formula 5) :=
  [Term.test, Unary.Alignment.assignTest, Probe.Logic.Finite.multipleTest,
   Probe.Logic.Finite.productTest, code false, code true, Probe.Logic.Vac.acceptCode,
   Unary.Alignment.Finite.code true, Unary.Alignment.Finite.code false,
   Unary.Subst.Finite.code]

def registrations := additional ++ [DecoderLookup.mpTest]

theorem smallRegistrations : ∀ p ∈ registrations, GraphKit.depth p ≤ 210 := by
  intro p hp
  rcases List.mem_append.mp hp with h | h
  · rcases List.mem_cons.mp h with rfl | i
    · exact Term.testSize.le.trans (by decide)
    rcases List.mem_cons.mp i with rfl|i
    · exact Unary.Alignment.assignTestDepth
    rcases List.mem_cons.mp i with rfl|i
    · exact Probe.Logic.Finite.multipleDepthSmall
    rcases List.mem_cons.mp i with rfl|i
    · exact Probe.Logic.Finite.productDepth
    rcases List.mem_cons.mp i with rfl|i
    · exact (codeSize false).trans (by decide)
    rcases List.mem_cons.mp i with rfl|i
    · exact (codeSize true).trans (by decide)
    rcases List.mem_cons.mp i with rfl|i
    · exact Probe.Logic.Vac.acceptCodeSize.trans (by decide)
    rcases List.mem_cons.mp i with rfl|i
    · exact Unary.Alignment.Finite.codeSize true
    rcases List.mem_cons.mp i with rfl|i
    · exact Unary.Alignment.Finite.codeSize false
    obtain rfl := List.mem_singleton.mp i
    exact Unary.Subst.Finite.codeSize
  exact DecoderLookup.mpSmall p h

abbrev registered := adjoinF :: Lookup.rows (DecoderLookup.tests ++ registrations)

theorem reorder : ∀ p ∈ Probe.Logic.laws additional, p ∈ registered := by
  unfold Probe.Logic.laws registered registrations lookupLaws Lookup.rows
  rw [List.map_append,List.map_append,List.map_append]
  intro p hp
  rcases List.mem_cons.mp hp with rfl|hp
  · exact List.mem_cons_self
  refine List.mem_cons.mpr (.inr ?_)
  simp only [List.mem_append] at hp ⊢
  rcases hp with i | ((i | i) | i)
  · exact .inl (.inr (.inl i))
  · exact .inl (.inl i)
  · exact .inl (.inr (.inr i))
  · exact .inr i

theorem retainLookup : ∀ p ∈ lookupLaws, p ∈ registered :=
  fun p h => reorder p (.tail _ (List.mem_append_right _ h))

theorem keepTable : ∀ p ∈ tableOf lookupLaws, p ∈ tableOf registered := by
  apply Mono.whereIncl
  intro a ha
  obtain ⟨x,hx,rfl⟩ := List.mem_map.mp ha
  exact List.mem_map_of_mem (retainLookup x hx)

theorem funding : Probe.Logic.Paid (tableOf registered) additional := by
  refine ⟨Probe.Logic.closedAt List.mem_cons_self,?_⟩
  intro p hp
  exact Probe.Logic.closedAt (reorder _ (.tail _
    (List.mem_append_left _ (List.mem_map_of_mem (f:=RawSeparate.sepF) hp))))

theorem withLaws {A B : List (HF.Formula 0)} {p q : HF.Formula 17} {d : Nat}
    (i : ∀ u ∈ A, u ∈ B) (h : D (p :: tableOf A) q d) : D (p :: tableOf B) q d := by
  apply h.weaken
  intro u hu
  rcases List.mem_cons.mp hu with rfl|hu
  · exact List.mem_cons_self
  refine .tail _ (Mono.whereIncl (A:=rowOf A) (B:=rowOf B) ?_ u hu)
  intro a ha
  obtain ⟨x,hx,rfl⟩ := List.mem_map.mp ha
  exact List.mem_map_of_mem (i x hx)

end Q5Bounds.Frontend.SetProof.Row.Rejection
end
