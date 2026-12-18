import Q5Bounds.Q5.Lower.Clock
import Q5Bounds.Q5.Lower.Graph

/-! # From a certified program to a standard numerical witness -/

namespace Q5Bounds.Q5.Lower
open LaverWA0 MoveLive
open YesMetaZFC.Logic YesMetaZFC.Logic.FirstOrder
open NumericalEndpoint (translate)
open MovePullFunding (Base)

variable {p : Matrix} {V d rank child m : Nat}

/-- A single fixed piece of code checked with a formal continuation
for the guarded numerical result in any admissible frame. -/
def ProgramAt (p : Matrix) (V d rank child : Nat) (j : Fin (V+1)) (code : Op) : Prop :=
  ∀ (m : Nat) (s : Base m V) (E : Evidence m V),
    Keeps tables E → Reserve tables d s → Services tables s j rank child (cutCost d 18) →
    ∀ k, E s (.kont (Clock.result m (translate p))) k →
      Checked tables Clock.Only E s code [k]

theorem ProgramAt.witnessAt {code : Op} {j : Fin (V+1)}
    (prg : ProgramAt p V d rank child j code)
    (hp : RawEndpoint.Bounded p) (wide : 12 ≤ V)
    (fits : formulaRank (translate p) + 1 ≤ V)
    (point : j.val = rank+2) (sub : child+2 ≤ V)
    (cost : last V (cutCost d 18 + 11) + 1 ≤ gridLimit)
    (hm : FiniteTable.PeriodAtLeast32 (tables m)) :
    ∃ n, n < m ∧ witnessed p n := by
  have ok : rank+2 ≤ V := by omega
  have eq : j = ⟨rank+2,by omega⟩ := Fin.ext point
  obtain ⟨s,ready⟩ := prepareAt hm ok sub cost
  rw [← eq] at ready
  apply Clock.witness (C := fun t => Services tables t j rank child (cutCost d 18)) hp wide fits ready.1 ready.2
  · intro u t fs services rows
    exact services.keep rows
  · intro t E keep money services k caller
    exact ⟨code,[k],prg _ t E keep money services k caller⟩

end Q5Bounds.Q5.Lower
