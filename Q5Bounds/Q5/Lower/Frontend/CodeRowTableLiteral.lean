import Q5Bounds.Q5.Lower.Frontend.CodeRowMPReachAddressCong
import Q5Bounds.Q5.Lower.Frontend.CodeRowLimitedTag

/-! # Comparing two explicit numeral witnesses

At a successor open the stored predecessor, without assuming the two
proofs were produced using the same parameters or identifiers.
-/
noncomputable section
namespace Q5Bounds.Frontend.SetProof.Row.Rejection.Probe.Logic.Special.Counter
open Q5Bounds.Q5.Lower
open LaverWA0 VonNeumannArithmetic
open CodeInduction DecoderArithmetic
open Source.Forcing.Arithmetic.Test (numeralF)
open MP.Witness.Reach (Base)
open SetArithmetic (rename)
open GraphKit (depth depth_ex depth_and)
open AddSeed (Pf pad ap extra get)
open Values (bind fit room carry)
open private Line.rename_num from Q5Bounds.Q5.Lower.Frontend.CodeLineTheory
variable {n j k : Nat} {Γ : List (HF.Formula n)} {x y a b : Fin n}

private theorem step (E : AddSeed.Env Γ) {d : Nat} (h : Pf Γ (.eq x y) d)
    (l : Pf Γ (successor x a) 24) (r : Pf Γ (successor y b) 24) :
    Pf Γ (.eq a b) (d+1440) := by
  let P := HF.Formula.eq x y
  let Q := successor y a
  have v := Unpair.shiftSucc (x:=x) (y:=y) (E.push P) (get List.mem_cons_self) (extra _ l)
  have u := AddAdvance.sameSucc (x:=y) (a:=a) ((E.push P).push Q)
    (get List.mem_cons_self) (extra _ (extra _ r))
  exact (u.inlineProof v).inlineProof h

theorem literalIdentity (A : Base Γ) (hj : j ≤ 31)
    (u : Pf Γ (numeralF x j) 24) (v : Pf Γ (numeralF y j) 24) :
    Pf Γ (.eq x y) (2000*j+256) := by
  induction j generalizing n with
  | zero =>
    exact pad (MP.Witness.Reach.Pure.zeroUnique A (pad u (by decide)) (pad v (by decide))) (by decide)
  | succ j ih =>
    let P := andF (numeralF 0 j) (successor 0 x.succ)
    let Q := andF (numeralF 0 j) (successor 0 y.succ.succ)
    let Δ := P :: Γ.map (rename Fin.succ)
    let Θ := Q :: Δ.map (rename Fin.succ)
    have e := bind Γ P
    have f := bind Δ Q
    have a := literalSizeAll x (j+1)
    have b := literalSizeAll y.succ (j+1)
    rw [numeralF,depth_ex] at a b
    have c : price P ≤ AddSeed.K := fit (by unfold P;omega)
    have d : price Q ≤ AddSeed.K := fit (by unfold Q;omega)
    have p : Pf Δ P 0 := get List.mem_cons_self
    have q : Pf Θ Q 0 := get List.mem_cons_self
    have t := carry f (p.left c)
    rw [Line.rename_num] at t
    have B := A.map (Force.comp e f)
    have s := step B.facts.data.basis.env (ih B (by omega) t (q.left d))
      (Values.succMap f (p.right c)) (q.right d)
    have r := carry e v
    rw [Line.rename_num,numeralF] at r
    have z := r.exE (p:=Q) (q:=.eq x.succ y.succ) s
      (room (by rw [depth_ex];unfold Q;omega)) (of_decide_eq_true rfl)
    rw [numeralF] at u
    exact pad (u.exE (p:=P) (q:=.eq x y) z (room (by rw [depth_ex];unfold P;omega))
      (of_decide_eq_true rfl)) (by omega)

theorem literalLess (A : Base Γ) (lt : j < k) (hk : k ≤ 31)
    (u : Pf Γ (numeralF x j) 24) (v : Pf Γ (numeralF y k) 24) :
    Pf Γ (.mem x y) (2000*k+256) := by
  induction k generalizing n with
  | zero => omega
  | succ k ih =>
    let P := andF (numeralF 0 k) (successor 0 y.succ)
    let Δ := P :: Γ.map (rename Fin.succ)
    have e := bind Γ P
    have a := literalSizeAll y (k+1)
    rw [numeralF,depth_ex] at a
    have c : price P ≤ AddSeed.K := fit (by unfold P;omega)
    have p : Pf Δ P 0 := get List.mem_cons_self
    have t := carry e u
    rw [Line.rename_num] at t
    have w : Pf Δ (Unpair.before x.succ 0) (2000*k+288) := by
      rcases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ lt) with h | rfl
      · exact pad (Unpair.left (ih (A.map e) h (by omega) t (p.left c))
          (of_decide_eq_true rfl) (of_decide_eq_true rfl)) (by omega)
      exact pad (Unpair.right (literalIdentity (A.map e) (by omega) t (p.left c))
        (of_decide_eq_true rfl) (of_decide_eq_true rfl)) (by omega)
    have w' := ap (AddAdvance.successorTest (pad (p.right c) (by decide)) x.succ).2 w
    rw [numeralF] at v
    exact pad (v.exE (p:=P) (q:=.mem x y) w' (room (by rw [depth_ex];unfold P;omega))
      (of_decide_eq_true rfl)) (by omega)

end Q5Bounds.Frontend.SetProof.Row.Rejection.Probe.Logic.Special.Counter
end
