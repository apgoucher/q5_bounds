import Q5Bounds.Q5.Lower.Frontend.CodeRowReportGuard
import Q5Bounds.Q5.Lower.Frontend.CodeRowLimitedTag
import Q5Bounds.Q5.Lower.Frontend.CodeRowMPReachProduct

/-! # Emitting badTag at the actual overflowing row

The two comparison witnesses are the slot for 31 and the actual
tag slot. The proof uses no properties of the other registers. -/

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

theorem emitted (A : Commutative.Facts Γ) (nx : Pf Γ (number x) 512)
    (nk : Pf Γ (number k) 512) (t : Pf Γ (numeralF x 31) 0)
    (h : Pf Γ (.mem x k) 48) : Pf Γ (tag k) (2^221) := by
  have E := A.data.basis.env
  have l : Pf Γ (lt32 x) 67000 := guardProof true A nx (fun _ => t)
  have r : Pf Γ (ltSucc k k) 67000 := guardProof false A nk (by simp)
  have lt := ltFrom A nx nk h
  have a : Build Γ (is31 x) AddSeed.K 38 := by
    apply Build.one (d:=26) x
    rw [Line.rename_and,Line.rename_num]
    exact (done t).and (done (E.refl x))
  have b : Build Γ (same k k) AddSeed.K 38 := by
    apply Build.one (d:=26) k
    exact (done (E.refl k)).and (done (E.refl k))
  have u : Build Γ (checkK x k) AddSeed.K (2^220+84) := by
    apply Build.one (d:=2^220+72) k
    rw [Line.rename_and,Line.rename_number,Line.rename_and,ltSuccMap,
      Line.rename_and,ltAtMap]
    exact (done nk).and ((done r).and (b.and (done lt)))
  have v : Build Γ (tag k) AddSeed.K (2^220+168) := by
    apply Build.one (d:=2^220+156) x
    rw [Line.rename_and,Line.rename_number,Line.rename_and,lt32Map,Line.rename_and]
    have a' (f : Fin (n+1) → Fin n) : rename f (is31 0) = is31 (f 0) := by
      rw [is31,Line.rename_ex,Line.rename_and,Line.rename_num]
      rfl
    have u' (f : Fin (n+1) → Fin n) :
        rename f (checkK 0 k.succ) = checkK (f 0) (f k.succ) := by
      rw [checkK,Line.rename_ex,Line.rename_and,Line.rename_number,Line.rename_and,ltSuccMap,
        Line.rename_and,ltAtMap]
      rfl
    rw [a',u']
    exact (done nx).and ((done l).and (a.and u))
  have sm : depth (tag k) ≤ 4000 := by
    have q : depth (lt32 (0 : Fin (n+1))) ≤ 1000 := guardSize true _
    have s : depth (ltSucc (0 : Fin (n+2)) k.succ.succ) ≤ 1000 := by
      simp only [ltSucc,cmp,addS,depth_ex,depth_and,Unpair.plusDepth]
      exact of_decide_eq_true rfl
    have p := literalSize (0 : Fin (n+2))
    have t' := ltSize (1 : Fin (n+2)) 0
    simp only [tag,checkK,is31,same,depth_ex,depth_and,AddAdvance.numDepth,depth]
    change depth (ltAt (Fin.succ (0 : Fin (n+1))) 0) ≤ 200 at t'
    omega
  exact pad (v (fit sm)) (by decide)

theorem emitTag (A : Commutative.Facts Γ) (nk : Pf Γ (number k) 0)
    (t : Pf Γ (numeralF x 31) 0) (h : Pf Γ (.mem x k) 0) :
    Pf Γ (tag k) (2^222) := by
  let Q := number x
  have a := emitted (x:=x) (A.map (Force.addContext Γ Q))
    (get List.mem_cons_self) (pad (extra Q nk) (by decide)) (extra Q t)
    (pad (extra Q h) (by decide))
  exact pad (a.inlineProof (tagNumber A t)) (by decide)

end Q5Bounds.Frontend.SetProof.Row.Rejection.Probe
end
