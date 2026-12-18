import Q5Bounds.Q5.Lower.Frontend.CodeRecognizeLogicalMove

/-! # Exhaustive internal elimination below a bounded numeral -/
noncomputable section
namespace Q5Bounds.Frontend.SetProof
open Q5Bounds.Q5.Lower
open LaverWA0 VonNeumannArithmetic
open Q5Bounds.Choice.SetForcing
open CodeInduction
open Source.Forcing Source.Forcing.Arithmetic.Test
open SetArithmetic (rename two three)
open GraphKit (depth depth_and depth_rename)
open private Line.rename_and Line.rename_comp from Q5Bounds.Q5.Lower.Frontend.CodeLineTheory

variable {n m d : Nat} {Γ : List (HF.Formula n)} {s : Fin 6 → Fin n}
namespace Row.Recognize
open Quantified (ax ap push room)
open Children (D cap answer lift up bindSlots)
open GraphKit (depth_ex)
variable {j e h : Nat} {p q r : HF.Formula n}

open private Line.rename_num from Q5Bounds.Q5.Lower.Frontend.CodeLineTheory

theorem belowNumeral {a k : Fin n} {t : Nat} (ht : t ≤ 28) (hd : 32 ≤ d)
    (hr : depth r ≤ 2000) (law : D Γ (membershipLaw n) d)
    (num : D Γ (numeralF a t) d) (mem : D Γ (.mem k a) d)
    (hits : ∀ i : Nat, i < t → D Γ ((numeralF k i).imp r) d) :
    D Γ r (d+80*t+200) := by
  induction t generalizing n with
  | zero =>
    rw [numeralF] at num
    have bad : D Γ ((HF.Formula.mem k a).imp .bot) (d+2) :=
      (num.allE k).enlarge (of_decide_eq_true rfl) le_rfl
    apply (Quantified.push (r.imp .bot) (ap bad mem)).impI.classical.enlarge
    · simp only [price,depth,cap]; omega
    · omega
  | succ t ih =>
    have small := numeralSize (i:=t+1) (by omega) a
    rw [numeralF] at num small
    let P := andF (numeralF 0 t) (successor 0 a.succ)
    let Δ := P :: Γ.map (rename Fin.succ)
    let R := rename Fin.succ r
    let A := HF.Formula.mem k.succ 0
    let B := HF.Formula.eq k.succ 0
    have low : depth R ≤ 2000 := (depth_rename ..).le.trans hr
    have u : D Δ P 0 := ax List.mem_cons_self
    have size : price P ≤ cap := room (by rw [depth_ex] at small; unfold P; omega)
    have base : D Δ (numeralF 0 t) d := (u.left size).enlarge le_rfl (by omega)
    have edge := u.right size
    have split : D Δ (andF ((HF.Formula.mem k.succ a.succ).imp (orF A B))
        ((orF A B).imp (.mem k.succ a.succ))) 26 :=
      (edge.allE k.succ).enlarge (of_decide_eq_true rfl) le_rfl
    have test : D Δ (orF A B) (d+51) :=
      (ap (split.left (of_decide_eq_true rfl)) (Quantified.push P (mem.subst Fin.succ))).enlarge
        le_rfl (by omega)
    have keep : D Δ (membershipLaw (n+1)) d := Quantified.push P (law.subst Fin.succ)
    have fire (i : Nat) (bound : i < t+1) : D Δ ((numeralF k.succ i).imp R) d := by
      have g := Quantified.push P ((hits i bound).subst Fin.succ)
      rw [rename,Line.rename_num] at g
      exact g
    have left : D (A :: Δ) R (d+80*t+200) :=
      ih (a:=0) (k:=k.succ) (by omega) low (Quantified.push A keep)
        (Quantified.push A base) ((ax List.mem_cons_self).enlarge le_rfl (Nat.zero_le _))
        (fun i h => Quantified.push A (fire i (by omega)))
    have refl : D (B :: Δ) B d := (ax List.mem_cons_self).enlarge le_rfl (Nat.zero_le _)
    have right := ap (Quantified.push B (fire t (by omega)))
      (moveNumber (by omega) (Quantified.push B keep) refl (Quantified.push B base))
    have elim := either (of_decide_eq_true rfl) (of_decide_eq_true rfl) low
      (close (of_decide_eq_true rfl) low left) (close (of_decide_eq_true rfl) low right)
    exact (num.exE (q:=r) (ap elim test) (safe (small.trans (by decide)))
      (safe hr)).enlarge le_rfl (by omega)

end Row.Recognize
end Q5Bounds.Frontend.SetProof
end
