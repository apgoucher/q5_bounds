import Q5Bounds.Q5.Lower.Frontend.CodeRecognizeRow

/-! # Transporting numerical tags by equality of sets -/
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

def sameMembers (x y z : Fin n) : HF.Formula n :=
  andF ((HF.Formula.mem z x).imp (.mem z y)) ((HF.Formula.mem z y).imp (.mem z x))

def membershipLaw (n : Nat) : HF.Formula n :=
  .all (.all ((HF.Formula.eq 1 0).imp (.all (sameMembers 2 1 0))))

theorem numeralSize {i : Nat} (hi : i ≤ 30) (x : Fin n) :
    depth (numeralF x i) ≤ 800 := by
  have b : ∀ k : Fin 31, depth (numeralF (0 : Fin 1) k) ≤ 800 := by decide +kernel
  have c := depth_rename (fun _ : Fin 1 => x) (numeralF 0 i)
  rw [Line.rename_num] at c
  exact c.le.trans (b ⟨i,by omega⟩)

variable {x y : Fin n}

private theorem same (law : D Γ (membershipLaw n) d) (h : D Γ (.eq x y) d) (z : Fin n) :
    D Γ (sameMembers x y z) (d+7) := by
  have a : D Γ ((HF.Formula.eq x y).imp (.all (sameMembers x.succ y.succ 0))) (d+4) :=
    ((law.allE x).allE y).enlarge (of_decide_eq_true rfl) le_rfl
  exact ((ap a h).allE z).enlarge (of_decide_eq_true rfl) (by omega)

private theorem composeSmall (hp : depth p ≤ 32) (hr : depth r ≤ 32)
    (a : D Γ (p.imp q) d) (b : D Γ (q.imp r) e) : D Γ (p.imp r) (max d e+4) := by
  have u := ap (Quantified.push p a) (ax List.mem_cons_self)
  exact (close (hp.trans (by decide)) (hr.trans (by decide))
    (ap (Quantified.push p b) u)).enlarge le_rfl (by omega)

private theorem moveEmpty (law : D Γ (membershipLaw n) d) (h : D Γ (.eq x y) d)
    (a : D Γ (empty y) d) : D Γ (empty x) (d+64) := by
  let Δ := Γ.map (rename Fin.succ)
  have f : D Δ (sameMembers x.succ y.succ 0) (d+7) :=
    same (law.subst Fin.succ) (x:=x.succ) (y:=y.succ) (h.subst Fin.succ) 0
  have b : D Δ ((HF.Formula.mem 0 y.succ).imp .bot) (d+2) :=
    ((a.subst Fin.succ).allE 0).enlarge (of_decide_eq_true rfl) le_rfl
  have c := composeSmall (of_decide_eq_true rfl) (of_decide_eq_true rfl)
    (f.left (of_decide_eq_true rfl)) b
  exact (c.allI (Δ:=Γ)).enlarge (of_decide_eq_true rfl) (by omega)

private theorem moveSuccessor {u : Fin n} (law : D Γ (membershipLaw n) d)
    (h : D Γ (.eq x y) d) (a : D Γ (successor u y) d) : D Γ (successor u x) (d+64) := by
  let Δ := Γ.map (rename Fin.succ)
  let Q := orF (.mem 0 u.succ) (.eq 0 u.succ)
  let Y := HF.Formula.mem 0 y.succ
  have f : D Δ (sameMembers x.succ y.succ 0) (d+7) :=
    same (law.subst Fin.succ) (x:=x.succ) (y:=y.succ) (h.subst Fin.succ) 0
  have b : D Δ (andF (Y.imp Q) (Q.imp Y)) (d+2) :=
    ((a.subst Fin.succ).allE 0).enlarge (of_decide_eq_true rfl) le_rfl
  have l := composeSmall (of_decide_eq_true rfl) (of_decide_eq_true rfl)
    (f.left (of_decide_eq_true rfl)) (b.left (of_decide_eq_true rfl))
  have r := composeSmall (of_decide_eq_true rfl) (of_decide_eq_true rfl)
    (b.right (of_decide_eq_true rfl)) (f.right (of_decide_eq_true rfl))
  exact ((l.andI r (of_decide_eq_true rfl)).allI (Δ:=Γ)).enlarge (of_decide_eq_true rfl) (by omega)

/-- Only the outside of a numerical witness needs to change. -/
theorem moveNumber {i : Nat} (hi : i ≤ 30) (law : D Γ (membershipLaw n) d)
    (h : D Γ (.eq x y) d) (a : D Γ (numeralF y i) d) :
    D Γ (numeralF x i) (d+180) := by
  cases i with
  | zero =>
    rw [numeralF] at a ⊢
    exact (moveEmpty law h a).enlarge le_rfl (by omega)
  | succ i =>
    have l := numeralSize hi y
    have r := numeralSize hi x
    rw [numeralF] at a l r ⊢
    refine (a.exE (q:=ex (andF (numeralF 0 i) (successor 0 x.succ))) (e:=d+124)
      ?_ (safe (l.trans (by decide))) (safe (r.trans (by decide)))).enlarge le_rfl (by omega)
    let P := andF (numeralF 0 i) (successor 0 y.succ)
    let Δ := P :: Γ.map (rename Fin.succ)
    have z : D Δ P 0 := ax List.mem_cons_self
    rw [depth_ex] at l
    have bp : price P ≤ cap := room (by unfold P; omega)
    have e : D Δ (membershipLaw (n+1)) (d+24) :=
      (Quantified.push P (law.subst Fin.succ)).enlarge le_rfl (by omega)
    have g : D Δ (.eq x.succ y.succ) (d+24) :=
      (Quantified.push P (h.subst Fin.succ)).enlarge le_rfl (by omega)
    have t := moveSuccessor e g ((z.right bp).enlarge le_rfl (by omega))
    refine Deriv.exFresh ?_ (room (r.trans (by decide)))
    rw [depth_ex] at r
    exact ((z.left bp).andI t (room (by omega))).enlarge le_rfl (by omega)

end Row.Recognize
end Q5Bounds.Frontend.SetProof
end
