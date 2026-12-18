import Q5Bounds.Q5.Lower.Frontend.CodeRowReportLocalMP

/-! # Invoking both local failures from a single scanner contract

The MP failure introduces the index of the current header only after
the scanner has fixed its limit. Pair projection recovers all seven
strict bounds in that extended context. -/

noncomputable section
namespace Q5Bounds.Frontend.SetProof.Row.Rejection.Probe
open Q5Bounds.Q5.Lower
open LaverWA0 VonNeumannArithmetic
open CodeInduction
open MatrixEval (P Arg shift)
open MatrixEval.RejectPath
open MatrixEval.Limited (assign top)
open Item1IntrinsicQuantified (N)
open SetArithmetic (rename two three)
open GraphKit (depth depth_and depth_rename depth_ex)
open private Line.rename_ex Line.rename_and Line.rename_comp Line.rename_number Line.rename_num
  from Q5Bounds.Q5.Lower.Frontend.CodeLineTheory
variable {n m d e : Nat} {Γ : List (HF.Formula n)} {Δ : List (HF.Formula m)}
  {f : Fin n → Fin m} {x y i j u v a b c k l z p q r s t w o L Z X D M h : Fin n}

open DecoderArithmetic
open AddSeed (Pf get ap extra pad K)
open Values (carry room fit)
open Source.Forcing.Arithmetic.Test (numeralF)
open private Line.rename_plus from Q5Bounds.Q5.Lower.Frontend.CodeLineTheory
open private Unpair.plusDepth from Q5Bounds.Q5.Lower.Frontend.CodeDecoderUnpairIntro

open Source.Forcing.Arithmetic.Test (pairF)
open MP.Witness.Reach (Base)
open MP.Witness.Mismatch (denied)
open Trail (Small)
open private Line.rename_pair from Q5Bounds.Q5.Lower.Frontend.CodeLineTheory

open MP.Witness.Mismatch (index indexMap)
open Decoded (mpLine mpBase mpTag mpIndex mpConclusion)

theorem localPrice {p : P} (s : Trail.Local p) (L Z X l D M i h k v : Fin n) :
    price (bad p L Z X l D M i h k v) + 64 ≤ Strong.K := by
  have a := Trail.Prepared.start
  have b := (((((((a.push 2).push 3).push 4).push 5).push 6).push 7).push 8)
  have h : depth (bad p L Z X l D M i h k v) ≤ 1000 + 400 * Line.ScreenDepth.cost p :=
    b.bound (pack v k h i M D l L Z X) p
  unfold Trail.Local at s
  unfold price Strong.K
  omega

theorem decodedMP (loc : LocalMP) {g : Fin 27 → Fin n}
    (e : Force.extend g denied Γ)
    (b : Bounded Γ L (g 22) (g 21) (g 16) (g 15) (g 14))
    (head : Parts Γ u (g 20) (g 16)) (Z l D M : Fin n) :
    Strong.Pf Γ (bad badMP L Z (g 22) l D M (g 21) (g 16) (g 15) (g 14)) (2^238) := by
  have A := mpBase.map e
  have line := mpLine.map e
  have t : Trees Γ (g 16) (g 14) u (g 20) (g 5) (g 4) (g 6) (g 3) (g 2)
      (g 7) (g 9) (g 8) :=
    ⟨head, Decoded.top.map e, Decoded.left.map e, Decoded.first.map e, Decoded.right.map e⟩
  have w := t.limits A b.nl (pad line.head (by decide)) (pad line.payload (by decide))
    b.head b.payload
  have a := carry e mpTag
  rw [Line.rename_num] at a
  exact loc A line b a t w (MP.Witness.Mismatch.atLine.map e)

theorem fromLocal (loc : LocalMP) : BoundedFailure badMP denied 22 21 16 15 14 := by
  intro n Γ g e L Z l D M b
  have h := carry e mpIndex
  rw [indexMap] at h
  let F := andF (number 0) (pairF 0 (g 20).succ (g 16).succ)
  let Δ := F :: Γ.map (rename Fin.succ)
  have v : Pf Δ F 0 := get List.mem_cons_self
  have j := Values.bind Γ F
  have r : price F ≤ AddSeed.K := by
    rw [price,depth_and,MP.Tag.size,AddAdvance.numDepth]
    decide
  have d : Parts Δ 0 (g 20).succ (g 16).succ :=
    ⟨pad (v.left r) (by decide),Values.num j (Values.num e mpConclusion),
      pad (v.right r) (by decide)⟩
  have t : Strong.Pf Δ (rename Fin.succ
      (bad badMP L Z (g 22) l D M (g 21) (g 16) (g 15) (g 14))) (2^238) := by
    rw [badMap]
    exact decodedMP loc (Force.comp e j) (b.map j) d Z.succ l.succ D.succ M.succ
  have u : Strong.Pf Γ (ex F) (2^227) := h.enlarge (by decide) le_rfl
  exact Strong.pad (u.exE (q:=bad badMP L Z (g 22) l D M (g 21) (g 16) (g 15) (g 14)) t
    (Strong.room ((MP.Witness.Mismatch.short ..).trans (by decide)))
    (localPrice Trail.mpLocal ..)) (by decide)

theorem Shared.mp (scan : Shared) (loc : LocalMP) : MP.Witness.Report :=
  scan Trail.mpLocal mpBase mpLine (fromLocal loc)

end Q5Bounds.Frontend.SetProof.Row.Rejection.Probe
end
