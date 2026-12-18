import Q5Bounds.Q5.Lower.Frontend.CodeRowFlagProduct
import Q5Bounds.Q5.Lower.Frontend.CodeRowFlagIndex
/-! # Assembling a marked product at its native output

Use precisely the pair, successor and product rows obtained from
the bounded graph. Only the two free variables require reflexivity.
-/
noncomputable section
namespace Q5Bounds.Frontend.SetProof.Row.Rejection.Flag
open Q5Bounds.Q5.Lower
open LaverWA0 VonNeumannArithmetic
open CodeInduction DecoderArithmetic
open Source.Forcing.Arithmetic.Test (pairF numeralF)
open MP.Witness.Reach (Base)
open MP.Witness.Reach.Grow (small)
open Strong (Pf pad get extra carry)
open SetArithmetic (rename two three)
open GraphKit (depth depth_and depth_ex depth_rename)
open private Line.rename_pair Line.rename_num Line.rename_number Line.rename_comp
  from Q5Bounds.Q5.Lower.Frontend.CodeLineTheory
variable {n m d h : Nat} {Γ : List (HF.Formula n)} {Δ : List (HF.Formula m)}
    {f : Fin n → Fin m} {x y a l o i j p t z : Fin n} {Q : HF.Formula n}

open Source.Forcing.Arithmetic (prodF)
open Source.Forcing.Arithmetic.Test.Definable (addr)
open MP.Witness.Reach.Pure (modulus modulusMap)
open private Line.rename_and Line.rename_prod
  from Q5Bounds.Q5.Lower.Frontend.CodeLineTheory
variable {M q D s v m' w : Fin n}

theorem closeValue (A : Base Γ) (eo : Pf Γ (numeralF o 0) d)
    (ei : Pf Γ (numeralF i 0) d) (ej : Pf Γ (numeralF j 0) d)
    (first : Pf Γ (pairF i j p) d) (middle : Pf Γ (pairF a p t) d)
    (last : Pf Γ (pairF o t z) d)
    (sz : Pf Γ (successor z s) d) (ms : Pf Γ (prodF M s v) d)
    (sv : Pf Γ (successor v m') d) (qm : Pf Γ (prodF q m' w) d)
    (sw : Pf Γ (successor w D) d) : Pf Γ (value a M q D) (d+600) := by
  let ρ := two a M
  have va : Trace Γ ρ Strong.K (d+2) (.var 0) a :=
    .var 0 (pad (Order.AtRank.refl (by decide) A.eq a) (by omega))
  have vm : Trace Γ ρ Strong.K (d+2) (.var 1) M :=
    .var 1 (pad (Order.AtRank.refl (by decide) A.eq M) (by omega))
  have u : Trace Γ ρ Strong.K (d+2) (addr 0) z :=
    .pair (.lit 0 (pad eo (by omega)))
      (.pair va (.pair (.lit 0 (pad ei (by omega))) (.lit 0 (pad ej (by omega)))
        (pad first (by omega))) (pad middle (by omega))) (pad last (by omega))
  have mod : Build Γ (modulus a M m') Strong.K (d+362) :=
    (Trace.succ (.mul vm (.succ u (pad sz (by omega))) (pad ms (by omega)))
      (pad sv (by omega))).graph
  have r : Build Γ (result a M w q) Strong.K (d+398) := by
    apply Build.one (d:=d+386) m'
    rw [Line.rename_and,modulusMap,Line.rename_prod]
    exact fun h => pad (mod.and (done qm) h) (by omega)
  have v : Build Γ (value a M q D) Strong.K (d+434) := by
    apply Build.one (d:=d+422) w
    rw [Line.rename_and,resultMap]
    exact fun h => pad (r.and (done sw) h) (by omega)
  exact pad (v (Strong.fit ((valueSize ..).trans (by decide)))) (by omega)

end Q5Bounds.Frontend.SetProof.Row.Rejection.Flag
end
