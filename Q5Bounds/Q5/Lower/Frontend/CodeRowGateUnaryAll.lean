import Q5Bounds.Q5.Lower.Frontend.CodeRowGateUnaryPivot
import Q5Bounds.Q5.Lower.Frontend.CodeRowGateSelect
import Q5Bounds.Q5.Lower.Frontend.CodeRowGatePositiveLaw
import Q5Bounds.Q5.Lower.Frontend.CodeRowGateRejectLabel

/-! # The universal clause on the internal assignment stack

The child is determined by the outer pairing. This identification is
made before either of the object and stack binders is specialised.
-/
noncomputable section
namespace Q5Bounds.Frontend.SetProof.Row.Rejection.Gate
open Q5Bounds.Q5.Lower
open LaverWA0 VonNeumannArithmetic
open CodeInduction
open MP.Witness.Reach (Base)
open Source.Forcing Source.Forcing.Arithmetic.Test
open SetArithmetic (rename two three)
open GraphKit (depth depth_and depth_rename depth_ex)
open Strong (Pf K ap get extra pad carry fit)
open HistoryAgreement.Graph (Ground formulaView formulaViewDepth)
open MP (sat satDepth satMap Move)
open private Line.rename_or Line.rename_ex Line.rename_and Line.rename_comp Line.rename_number
  Line.rename_num Line.rename_pair from Q5Bounds.Q5.Lower.Frontend.CodeLineTheory
variable {n m d e k : Nat} {Γ : List (HF.Formula n)} {Δ : List (HF.Formula m)}
    {f : Fin n → Fin m} {p q : HF.Formula n}
    {U D a b c i j x y u v t σ z : Fin n}

open Propositional (law)

theorem fromAll (C : MP.Context Γ U) (tag : Pf Γ (numeralF t 9) 0)
    (outer : Pf Γ (pairF t x a) 0) :
    Move Γ (formulaView U D a σ) (onStacks U D x σ) (2^226) := by
  have L := Label.ofPair C (pad tag (by decide)) (pad outer (by decide)) (by decide)
  have branch : Move Γ (allCase U D a σ) (onStacks U D x σ) (2^225+6400+54) := by
    unfold allCase
    apply Move.eliminate
    rw [onStacksMap]
    have h : Force.extend Fin.succ Γ (Γ.map (rename Fin.succ)) :=
      fun _ i => List.mem_map_of_mem i
    have b := matchOne (k:=9) (C.map h) (MP.Tag.mapPair h outer) (by decide)
      (onStacks 0 1 2 3) (onStacksSize ..) D.succ 0 σ.succ
    rw [onStacksMap,onStacksMap] at b
    exact b
  unfold formulaView
  exact selectMoves (L.atomCase (by decide))
    (Move.eliminate (L.fresh.oneCase 4 (by decide) (by decide)))
    (Move.eliminate (Move.eliminate (L.fresh.fresh.pairCase 5 (by decide) (by decide))))
    (Move.eliminate (Move.eliminate (L.fresh.fresh.pairCase 6 (by decide) (by decide))))
    (Move.eliminate (Move.eliminate (L.fresh.fresh.pairCase 7 (by decide) (by decide))))
    (Move.eliminate (Move.eliminate (L.fresh.fresh.pairCase 8 (by decide) (by decide))))
    branch (Move.eliminate (L.fresh.oneCase 10 (by decide) (by decide))) (by decide)

theorem universalShort (A : Base Γ) (G : Ground Γ U) (live : Pf Γ (.mem σ U) 8192)
    (na : Pf Γ (number a) 512) (nt : Pf Γ (number t) 512) (nx : Pf Γ (number x) 512)
    (tag : Pf Γ (numeralF t 9) 0) (outer : Pf Γ (pairF t x a) 0) :
    Pf Γ (law (sat U D a σ) (onStacks U D x σ)) (2^232+2048) := by
  let Q := onStacks U D x σ
  refine lawOfViewShort G na ((onStacksSize ..).trans (by decide))
    (fromAll (baseContext A G) tag outer) ?_
  have h := tagNine A D nt nx tag outer
  have q : Pf (Q :: Γ) Q 0 := get List.mem_cons_self
  have z := introduceAll (extra Q h.1) (extra Q h.2) q
  exact pad (universalView (extra Q live) z) (by decide)

theorem universal (A : Base Γ) (G : Ground Γ U) (live : Pf Γ (.mem σ U) 8192)
    (na : Pf Γ (number a) 512) (nt : Pf Γ (number t) 512) (nx : Pf Γ (number x) 512)
    (tag : Pf Γ (numeralF t 9) 0) (outer : Pf Γ (pairF t x a) 0) :
    Pf Γ (law (sat U D a σ) (onStacks U D x σ)) (2^233) :=
  Strong.pad (universalShort A G live na nt nx tag outer) (by decide)

end Q5Bounds.Frontend.SetProof.Row.Rejection.Gate
end
