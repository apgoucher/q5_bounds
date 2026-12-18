import Q5Bounds.Q5.Lower.Frontend.CodeRowReportLt
import Q5Bounds.Q5.Lower.Frontend.CodeRowMPReachAddressBase

/-! Recover membership from the guard in the universal step. The
bound witness and the output of addition are distinct graph slots.
Transport the strict inequality across their equality only at the end. -/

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

open MP.Witness.Reach.Pure (openTwo)

theorem read {P Q : HF.Formula (n+1)} {T : HF.Formula n} (h : Pf Γ (ex (andF P Q)) d)
    (sm : depth (ex (andF P Q)) ≤ 2000) (st : depth T ≤ 2000)
    (use : ∀ {Δ : List (HF.Formula (n+1))}, Force.extend Fin.succ Γ Δ →
      Pf Δ P 24 → Pf Δ Q 24 → Pf Δ (rename Fin.succ T) e) :
    Pf Γ T (max d e+48) := by
  let p := andF P Q
  have g : Pf (p :: Γ.map (rename Fin.succ)) p 0 := get List.mem_cons_self
  have f := fit (p:=p) (by unfold p; rw [depth_ex] at sm; omega)
  have a := use (Values.bind Γ p) (g.left f) (g.right f)
  exact pad (h.exE (q:=T) a (room (sm.trans (by decide))) (room (st.trans (by decide)))) (by omega)

theorem numMove (E : AddSeed.Env Γ) (a : Pf Γ (number i) 24)
    (e : Pf Γ (.eq j i) 24) : Pf Γ (number j) 512 := by
  have s : AddAdvance.Agree Γ (fun _ : Fin 1 => i) (fun _ => j) 29 :=
    fun _ => ⟨E.symm e, pad e (by decide)⟩
  have c := AddAdvance.congrFull E (number 0) (of_decide_eq_true rfl) _ _ s (by decide)
  rw [Line.rename_number,Line.rename_number,AddAdvance.numDepth] at c
  exact pad (ap c a) (by decide)

theorem ltTo (A : Commutative.Facts Γ) (h : Pf Γ (ltAt x y) 0) :
    Pf Γ (.mem x y) (2^220) := by
  have s := ltSize x y
  unfold ltAt cmp at h s
  refine pad (read (T:=.mem x y) (e:=67000) h (s.trans (by decide))
    (of_decide_eq_true rfl) ?_) (by decide)
  intro Δ i ni p
  rw [depth_ex,depth_and] at s
  have s' : depth (ex (andF (addS x.succ.succ 1 0) (.eq 0 y.succ.succ))) ≤ 2000 := by omega
  refine pad (read (T:=.mem x.succ y.succ) (e:=66500) p s'
    (of_decide_eq_true rfl) ?_) (by decide)
  intro Θ j a ez
  rw [depth_ex,depth_and] at s'
  unfold addS at a s'
  refine pad (openTwo (T:=.mem x.succ.succ y.succ.succ) (e:=66000)
    a (by omega) (of_decide_eq_true rfl) ?_) (by decide)
  intro Ξ k ex' t b
  refine pad (read (T:=.mem x.succ.succ.succ.succ y.succ.succ.succ.succ)
    (e:=65900) t (of_decide_eq_true rfl) (of_decide_eq_true rfl) ?_) (by decide)
  intro Λ l ej v
  have u := Force.comp k l
  have w := Force.comp j u
  have C := A.map (Force.comp i w)
  have E := C.data.basis.env
  have e₁ : Pf Λ (.eq 2 x.succ.succ.succ.succ.succ) 24 := carry l ex'
  have e₂ : Pf Λ (.eq 3 y.succ.succ.succ.succ.succ) 24 := carry u ez
  have nj := numMove (i:=4) (j:=0) E (Values.num w ni) ej
  have t' := Difference.reverse (i:=0) (x:=2) (t:=1) (y:=3) C.data C.compare C.difference
    nj (pad v (by decide)) (Unpair.plusMap l b)
  exact pad (ap (E.mem e₁ e₂) t') (by decide)

end Q5Bounds.Frontend.SetProof.Row.Rejection.Probe
end
