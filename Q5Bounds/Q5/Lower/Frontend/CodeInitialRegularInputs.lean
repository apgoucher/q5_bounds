import Q5Bounds.Q5.Lower.Frontend.ForcingGraphGapData
import Q5Bounds.Q5.Lower.Frontend.ForcingBinaryReflect

/-! # Local data for the regular-limit argument at the critical point -/
noncomputable section
namespace Q5Bounds.Frontend.SetProof.GraphCollect.Assemble.Gap.Initial
open Q5Bounds.Q5.Lower
open LaverWA0 VonNeumannArithmetic
open CodeInduction
open SetArithmetic (rename two three)
open GraphKit
open Force (Pf K get ap pad extend carry)
open Measure.Pinned (registered binary image emptyTail emptyProof renBinary bothWays)
open GraphKit.Premise (atIndex)
open Q5Bounds.Theory (ordinalFormula)
open Order.Compose (Hit Goal done small)
open private Line.rename_comp Line.rename_and Line.rename_ex
  from Q5Bounds.Q5.Lower.Frontend.CodeLineTheory
variable {n m d h k : Nat} {Γ : List (HF.Formula n)} {Δ : List (HF.Formula m)}
  {f : Fin n → Fin m} {E x y z u v w κ l W R U i a b r t : Fin n}
  {P : HF.Formula 3} {p q : HF.Formula n}

/-- The requested level is fixed, as are all its members. -/
def fixedLevel (E α : Fin n) : HF.Formula n :=
  ex (andF (Order.Compose.level α.succ 0) (andF (entry E.succ 0 0)
    (.all (.imp (.mem 0 1) (entry E.succ.succ 0 0)))))

structure Regular (Γ : List (HF.Formula n)) (E R κ l : Fin n) : Prop where
  equality : Order.EqEnv Γ
  domain : Pf Γ (total E R) 0
  inside : Pf Γ (covered E R) 0
  reflect : Pf Γ (atIndex (Binary.law Orders.badF) R) 0
  bad : Pf Γ (registered E (.move Orders.badF)) 0
  value : Pf Γ (registered E (.move Orders.valueF)) 0
  row : Pf Γ (registered E (.move (entry 0 1 2 : HF.Formula 3))) 0
  above : Pf Γ (registered E (.move Orders.above)) 0
  critical : Pf Γ (.mem κ l) (2^238)
  edge : Pf Γ (entry E κ l) (2^238)
  fixed : ∀ {m} {Δ : List (HF.Formula m)} {f : Fin n → Fin m}, Force.extend f Γ Δ →
    ∀ x, Pf Δ (.mem x (f κ)) 0 → Pf Δ (entry (f E) x x) (2^238)
  level : ∀ {m} {Δ : List (HF.Formula m)} {f : Fin n → Fin m}, Force.extend f Γ Δ →
    ∀ α, Pf Δ (.mem α (f κ)) 0 → Pf Δ (fixedLevel (f E) α) (2^238)

theorem Regular.map (s : Regular Γ E R κ l) (j : Force.extend f Γ Δ) :
    Regular Δ (f E) (f R) (f κ) (f l) := by
  have r := carry j s.reflect
  rw [renIndex] at r
  exact ⟨s.equality.map j,carry j s.domain,carry j s.inside,r,
    renLaw _ j s.bad,renLaw _ j s.value,renLaw _ j s.row,renLaw _ j s.above,
    carry j s.critical,carry j s.edge,
    fun h => s.fixed (Force.comp j h),fun h => s.level (Force.comp j h)⟩

end Q5Bounds.Frontend.SetProof.GraphCollect.Assemble.Gap.Initial
end

