import Q5Bounds.Q5.Lower.Frontend.CodeRecognizeLogical
import Q5Bounds.Q5.Lower.Frontend.CodeDecoderArithmeticSplit

/-! # Numerical witnesses for the rule packet

Use the actual omega member of the region retained by the book.
The number 28 is constructed internally by 28 applications of
inductiveness. Keep the following three successive pairs for the
packet, using the reverse omega clause to type the last member.
-/
noncomputable section
namespace Q5Bounds.Frontend.SetProof.Row.Input
open Q5Bounds.Q5.Lower
open LaverWA0 VonNeumannArithmetic
open CodeInduction
open Source.Forcing.Arithmetic.Test (numeralF pairF)
open SetArithmetic (rename)
open GraphKit (depth depth_and depth_rename depth_ex)
open private Line.rename_ex Line.rename_and Line.rename_num Line.rename_pair Line.rename_comp
  Line.rename_number from Q5Bounds.Q5.Lower.Frontend.CodeLineTheory
open Children (D cap)
open Quantified (ax ap push)
open Recognize (triple safe carry)
variable {n m d e : Nat} {Γ : List (HF.Formula n)} {x y z w : Fin n} {p : HF.Formula n}

open private LaverWA0.VonNeumannArithmetic.inductiveSet from Q5Bounds.Theory.VonNeumannArithmetic

private abbrev induct (w : Fin n) := LaverWA0.VonNeumannArithmetic.inductiveSet w

private def label (w : Fin n) (j : Nat) :=
  ex (andF (numeralF 0 j) (.mem 0 w.succ))

def ladder : HF.Formula 4 :=
  andF (andF (numeralF 3 28) (successor 3 2))
    (triple (successor 2 1) (successor 1 0) (number 0))

def labels : HF.Formula 0 := Prepared.telescope 0 4 ladder

private theorem raise (u : HF.Formula (n+1)) (a : D Γ p d) :
    D (u :: Γ.map (rename Fin.succ)) (rename Fin.succ p) d :=
  Quantified.push _ (a.subst Fin.succ)

private theorem labelSize {j : Nat} (w : Fin n) (hj : j ≤ 30) :
    price (label w j)+64 ≤ cap := by
  have h := Recognize.numeralSize hj (0 : Fin (n+1))
  rw [price,label,depth_ex,depth_and,depth]
  unfold cap
  omega

private theorem further (a : D Γ (induct w) 24) (u : D Γ (.mem x w) 24) :
    D Γ (ex (andF (successor x.succ 0) (.mem 0 w.succ))) 51 := by
  have h := a.right (of_decide_eq_true rfl)
  exact ((h.allE x).mp u).enlarge (of_decide_eq_true rfl) le_rfl

private theorem first (a : D Γ (induct w) 24) {j : Nat} (hj : j ≤ 28) :
    D Γ (label w j) (144 + 144*j) := by
  induction j with
  | zero =>
    rw [label,numeralF]
    exact (a.left (of_decide_eq_true rfl)).enlarge le_rfl (by decide)
  | succ j ih =>
    let t := andF (numeralF (0 : Fin (n+1)) j) (.mem 0 w.succ)
    let u := andF (successor (1 : Fin (n+2)) 0) (.mem 0 w.succ.succ)
    let Δ := t :: Γ.map (rename Fin.succ)
    let Θ := u :: Δ.map (rename Fin.succ)
    have b : D Δ t 0 := ax List.mem_cons_self
    have c : D Θ u 0 := ax List.mem_cons_self
    have low : price t ≤ cap := by
      have h := labelSize w (show j ≤ 30 by omega)
      rw [price,label,depth_ex] at h
      unfold t price
      omega
    have h : D Δ (ex u) 51 := further (raise t a) (b.right low)
    have v := raise u (b.left low)
    rw [Line.rename_num] at v
    have f := Recognize.nextNumeral (by omega) v (c.left (of_decide_eq_true rfl))
    have g : D Θ (rename Fin.succ (label w.succ (j+1))) 96 := by
      have lim := labelSize w.succ (show j+1 ≤ 30 by omega)
      unfold label at lim ⊢
      apply Deriv.exFresh
      · exact f.andI (c.right (of_decide_eq_true rfl)) (by
          rw [price,depth_ex] at lim
          unfold price
          omega)
      · omega
    have z : D Δ (label w.succ (j+1)) 144 :=
      h.exE g (of_decide_eq_true rfl) (labelSize _ (by omega))
    have lifted : D Δ (rename Fin.succ (label w (j+1))) 144 := by
      rw [label,Line.rename_ex,Line.rename_and,Line.rename_num]
      exact z
    exact ((ih (by omega)).exE lifted (labelSize w (by omega))
      (labelSize w (by omega))).enlarge le_rfl (by omega)

def domain (w : Fin n) : HF.Formula n := .all (Superhuge.both (.mem 0 w.succ) (number 0))

private theorem memberType (a : D Γ (domain w) 24) (u : D Γ (.mem x w) 24) :
    D Γ (number x) 51 := by
  have g : D Γ (Superhuge.both (.mem x w) (number x)) 26 :=
    (a.allE x).enlarge (of_decide_eq_true rfl) le_rfl
  exact ap (g.left (of_decide_eq_true rfl)) u

private theorem make (t : D Γ (numeralF x 28) 24) (u : D Γ (successor x y) 24)
    (v : D Γ (successor y z) 24) {j : Fin n} (a : D Γ (successor z j) 24)
    (b : D Γ (number j) 51) :
    D Γ (rename Fin.elim0 labels) 171 := by
  let f : Fin 4 → Fin n := Fin.cases j (Fin.cases z (Fin.cases y (fun _ => x)))
  have k : D Γ (rename f ladder) 123 := by
    rw [ladder,triple,Line.rename_and,Line.rename_and,Line.rename_num,
      Line.rename_and,Line.rename_and,Line.rename_number]
    have q := v.andI (a.andI b (of_decide_eq_true rfl)) (of_decide_eq_true rfl)
    have r := Recognize.numeralSize (i:=28) (by decide) x
    have v₁ : depth (successor x y) ≤ 8 := of_decide_eq_true rfl
    have v₂ : depth (triple (successor y z) (successor z j) (number j)) ≤ 100 :=
      of_decide_eq_true rfl
    have v₃ : depth (andF (numeralF x 28) (successor x y)) ≤ 900 := by
      rw [depth_and]
      omega
    exact (t.andI u (by unfold price cap; omega)).andI q (by
      rw [price,depth_and]
      unfold cap
      unfold triple at v₂
      omega)
  have h := Prepared.closeBlock (r:=0) (m:=4) (f:=f) (u:=ladder) k
    (by decide +kernel)
  rw [show f ∘ Prepared.shiftSlots 0 4 = Fin.elim0 from funext fun i => i.elim0] at h
  exact h

theorem reduceLabels {a : HF.Formula (n+1)} (h : D Γ (ex a) d)
    (g : D (a :: Γ.map (rename Fin.succ)) (rename Fin.elim0 labels) e)
    (low : price (ex a)+64 ≤ cap) :
    D Γ (rename Fin.elim0 labels) (max d e+48) := by
  apply h.exE _ low (by rw [price,depth_rename]; decide +kernel)
  rw [Line.rename_comp,show Fin.succ ∘ (Fin.elim0 : Fin 0 → Fin n) = Fin.elim0
    from funext fun i => i.elim0]
  exact g

theorem fromDomain (a : D Γ (induct w) 24) (b : D Γ (domain w) 24) :
    D Γ (rename Fin.elim0 labels) 4224 := by
  let A := andF (numeralF (0 : Fin (n+1)) 28) (.mem 0 w.succ)
  let B := andF (successor (1 : Fin (n+2)) 0) (.mem 0 w.succ.succ)
  let C := andF (successor (1 : Fin (n+3)) 0) (.mem 0 w.succ.succ.succ)
  let F := andF (successor (1 : Fin (n+4)) 0) (.mem 0 w.succ.succ.succ.succ)
  let Δ := A :: Γ.map (rename Fin.succ)
  let Θ := B :: Δ.map (rename Fin.succ)
  let Φ := C :: Θ.map (rename Fin.succ)
  let Ψ := F :: Φ.map (rename Fin.succ)
  have x : D Δ A 0 := ax List.mem_cons_self
  have y : D Θ B 0 := ax List.mem_cons_self
  have z : D Φ C 0 := ax List.mem_cons_self
  have t : D Ψ F 0 := ax List.mem_cons_self
  have l := first a (j:=28) (by decide)
  have low : price A ≤ cap := by
    have o := labelSize w (j:=28) (by decide)
    rw [price,label,depth_ex] at o
    unfold price A
    omega
  have m : D Δ (ex B) 51 :=
    further (x:=0) (w:=w.succ) (raise A a) (x.right low)
  have r : D Θ (ex C) 51 :=
    further (x:=0) (w:=w.succ.succ) (raise B (raise A a)) (y.right (of_decide_eq_true rfl))
  have s : D Φ (ex F) 51 :=
    further (x:=0) (w:=w.succ.succ.succ) (raise C (raise B (raise A a))) (z.right (of_decide_eq_true rfl))
  have p := raise F (raise C (raise B (x.left low)))
  simp only [Line.rename_num] at p
  have q := memberType (x:=(0 : Fin (n+4))) (w:=w.succ.succ.succ.succ)
    (raise F (raise C (raise B (raise A b)))) (t.right (of_decide_eq_true rfl))
  have k : D Ψ (rename Fin.elim0 labels) 171 :=
    make (x:=3) (y:=2) (z:=1) (j:=0) p
      (raise F (raise C (y.left (of_decide_eq_true rfl))))
      (raise F (z.left (of_decide_eq_true rfl))) (t.left (of_decide_eq_true rfl)) q
  have i := reduceLabels s k (of_decide_eq_true rfl)
  have j := reduceLabels r i (of_decide_eq_true rfl)
  have o := reduceLabels m j (of_decide_eq_true rfl)
  exact reduceLabels l o (labelSize w (by decide))

end Q5Bounds.Frontend.SetProof.Row.Input
end
