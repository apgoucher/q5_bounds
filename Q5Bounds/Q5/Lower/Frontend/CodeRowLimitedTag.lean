import Q5Bounds.Q5.Lower.Frontend.CodeRowReportLt

/-! The literal used to test the rejection cutoff is a number even
before the arithmetic comparison is opened. This needs only a finite
induction on its external label. -/

noncomputable section
namespace Q5Bounds.Frontend.SetProof.Row.Rejection.Probe
open Q5Bounds.Q5.Lower
open LaverWA0 VonNeumannArithmetic
open CodeInduction DecoderArithmetic
open Source.Forcing.Arithmetic.Test (numeralF)
open SetArithmetic (rename)
open GraphKit (depth depth_ex depth_and)
open AddSeed (Pf pad get extra)
open Values (bind room fit)
variable {n j : Nat} {Γ : List (HF.Formula n)} {x : Fin n}

theorem literalSizeAll (x : Fin n) (j : Nat) : depth (numeralF x j) ≤ 14*j+8 := by
  induction j generalizing n with
  | zero => rw [numeralF]; exact of_decide_eq_true rfl
  | succ j ih =>
    rw [numeralF,depth_ex,depth_and,AddAdvance.succDepth]
    have := ih (0 : Fin (n+1))
    omega

theorem literalNumber (A : Commutative.Facts Γ) (small : j ≤ 31)
    (t : Pf Γ (numeralF x j) 24) : Pf Γ (number x) (700*j+200) := by
  induction j generalizing n with
  | zero => rw [numeralF] at t; exact pad (Commutative.emptyNumber A.data.basis.env t) (by decide)
  | succ j ih =>
    let P := andF (numeralF 0 j) (successor 0 x.succ)
    let Δ := P :: Γ.map (rename Fin.succ)
    have sm := literalSizeAll x (j+1)
    rw [numeralF] at sm t
    change depth (ex P) ≤ 14*(j+1)+8 at sm
    have w : Pf Δ P 0 := get List.mem_cons_self
    have b : price P ≤ AddSeed.K := fit (by rw [depth_ex] at sm; omega)
    have F := A.map (bind Γ P)
    have a := ih F (by omega) (w.left b)
    let Q := number (0 : Fin (n+1))
    have c := AddAdvance.isSuccNumber (x:=0) (F.data.basis.env.push Q)
      (get List.mem_cons_self) (extra Q (w.right b))
    exact pad (t.exE (p:=P) (q:=number x) (c.inlineProof a)
      (room (by omega)) (of_decide_eq_true rfl)) (by omega)

theorem tagNumber (A : Commutative.Facts Γ) (t : Pf Γ (numeralF x 31) 0) :
    Pf Γ (number x) 100000 :=
  pad (literalNumber A (by decide : 31 ≤ 31) (pad t (by decide))) (by decide)

end Q5Bounds.Frontend.SetProof.Row.Rejection.Probe
end
