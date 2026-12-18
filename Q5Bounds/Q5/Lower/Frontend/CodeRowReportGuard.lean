import Q5Bounds.Q5.Lower.Frontend.CodeRowReportReverse
import Q5Bounds.Q5.Lower.Frontend.CodeRowReportSyntax

/-! # Both comparison witnesses meet the compiler's own strict bounds

For the literal left operand the bound is the integer 32. For the
right operand the bound is the successor of the tag variable.
Both use the same positive-difference witnesses. -/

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

def rhs (b : Bool) (x y : Fin n) := if b then numeralF y 32 else suc x y

def guardAt (b : Bool) (x : Fin n) := cmp x (rhs b x.succ.succ 0)

theorem rhsMap (b : Bool) (f : Fin n → Fin m) (x y : Fin n) :
    rename f (rhs b x y) = rhs b (f x) (f y) := by
  cases b
  · exact sucMap ..
  · exact Line.rename_num ..

theorem guardMap (b : Bool) (f : Fin n → Fin m) (x : Fin n) :
    rename f (guardAt b x) = guardAt b (f x) := by
  rw [guardAt,cmp,Line.rename_ex,Line.rename_and,Line.rename_number,
    Line.rename_ex,Line.rename_and,addSMap,rhsMap]
  rfl

theorem literalSize (x : Fin n) : depth (numeralF x 31) ≤ 800 := by
  rw [← Line.rename_num (fun _ : Fin 1 => x) 0 31,depth_rename]
  decide +kernel

theorem guardSize (b : Bool) (x : Fin n) : depth (guardAt b x) ≤ 1000 := by
  rw [guardAt,cmp,depth_ex,depth_and,depth_ex,depth_and,AddAdvance.numDepth]
  have r : depth (rhs b x.succ.succ 0) ≤ 900 := by
    cases b
    · exact of_decide_eq_true rfl
    change depth (numeralF (0 : Fin (n+2)) 32) ≤ _
    rw [numeralF,depth_ex,depth_and,AddAdvance.succDepth]
    have := literalSize (0 : Fin (n+3))
    omega
  have s : depth (addS x.succ.succ 1 0) ≤ 200 := by
    simp only [addS,depth_ex,depth_and,Unpair.plusDepth]
    exact of_decide_eq_true rfl
  omega

theorem finishGuard {b : Bool} (A : Commutative.Facts Γ) (ni : Pf Γ (number i) 24)
    (s : Pf Γ (successor i t) 24) (a : Pf Γ (plus x t y) 24)
    (g : Pf Γ (rhs b x y) 60) : Pf Γ (guardAt b x) 204 := by
  have v : Build Γ (guardAt b x) AddSeed.K 204 := by
    apply Build.one (d:=192) i
    rw [Line.rename_and,Line.rename_number,Line.rename_ex,Line.rename_and,addSMap,rhsMap]
    refine Build.and (e:=168) (done ni) ?_
    apply Build.one (d:=156) y
    rw [Line.rename_and,addSMap,rhsMap]
    exact (done (addMake A.data.basis.env s a)).and (done g)
  exact v (fit ((guardSize ..).trans (by decide)))

theorem byGap {b : Bool} (A : Commutative.Facts Γ)
    (a : Pf Γ (Difference.gap x y) 65536) (g : Pf Γ (rhs b x y) 60) :
    Pf Γ (guardAt b x) 66000 := by
  have l := Difference.gapSize x y
  have u := guardSize b x
  unfold Difference.gap Difference.tail at a l
  refine pad (read (T:=guardAt b x) (e:=300) a (l.trans (by decide))
    (u.trans (by decide)) ?_) (by decide)
  intro Δ i ni h
  rw [guardMap]
  rw [depth_ex,depth_and] at l
  refine pad (read (T:=guardAt b x.succ) (e:=204) h (by omega)
    ((guardSize ..).trans (by decide)) ?_) (by decide)
  intro Θ j s p
  rw [guardMap]
  have k := Force.comp i j
  have v := carry k g
  rw [rhsMap] at v
  exact finishGuard (i:=1) (t:=0) (y:=y.succ.succ) (A.map k) (Values.num j ni) s p v

theorem guardProof (b : Bool) (A : Commutative.Facts Γ) (nx : Pf Γ (number x) 512)
    (v : b = true → Pf Γ (numeralF x 31) 0) : Pf Γ (guardAt b x) 67000 := by
  refine pad (Values.pickSucc (p:=guardAt b x) (e:=66512) A.data nx
    ((guardSize ..).trans (by decide)) ?_) (by decide)
  intro m Δ f j y ny s
  rw [guardMap]
  have E := (A.map j).data.basis.env
  have h := AddAdvance.selfMember E (pad s (by decide))
  have g : Pf Δ (rhs b (f x) y) 60 := by
    cases b
    · exact sucMake E s
    have a := carry j (v rfl)
    rw [Line.rename_num] at a
    change Pf Δ (numeralF y 32) 60
    rw [numeralF]
    have r : Build Δ (numeralF y 32) AddSeed.K 60 := by
      rw [numeralF]
      apply Build.one (d:=48) (f x)
      rw [Line.rename_and,Line.rename_num]
      exact (done a).and (done s)
    rw [numeralF] at r
    apply r
    apply fit
    rw [depth_ex,depth_and,AddAdvance.succDepth]
    have := literalSize (0 : Fin (m+1))
    omega
  let P := HF.Formula.mem (f x) y
  have C := A.map (Force.comp j (Force.addContext Δ P))
  have l := Difference.forward C.data C.difference (extra P (Values.num j nx))
    (pad (extra P ny) (by decide)) (get List.mem_cons_self)
  exact (byGap C l (extra P g)).inlineProof h

end Q5Bounds.Frontend.SetProof.Row.Rejection.Probe
end
