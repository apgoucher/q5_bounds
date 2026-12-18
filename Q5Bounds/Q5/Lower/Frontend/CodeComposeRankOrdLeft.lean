import Q5Bounds.Q5.Lower.Frontend.CodeComposeRankOrdRight
import Q5Bounds.Q5.Lower.Frontend.CodeOrderDoubleton

/-! # Every member of an ordinal's computed rank belongs to the ordinal

Read the trace backwards at the given member. The child computation has
an ordinal input, so the induction hypothesis identifies its output.
-/
noncomputable section
namespace Q5Bounds.Frontend.SetProof.Order.Compose.Rho
open Q5Bounds.Q5.Lower
open LaverWA0 VonNeumannArithmetic
open CodeInduction CodeInduction.ForcedFinish
open Force (Pf get ap pad)
open Q5Bounds.Theory (ordinalFormula)
variable {n : Nat} {Γ : List (HF.Formula n)} {s t x w : Fin n}

private theorem belowChild (eq : EqEnv Γ) (o : Pf Γ (ordinalFormula s) 0)
    (h : Pf Γ (.mem t s) 24) (same : Pf Γ (.eq w t) 160)
    (sx : Pf Γ (step x w) 24) : Pf Γ (.mem x s) 256 := by
  have a := eq.push (.mem x w)
  have m := ap (a.mem (a.refl x) (extra _ same)) (get (d:=0) List.mem_cons_self)
  have l := trans (extra (.mem x w) o) (extra _ h) m
  have b := eq.push (.eq x w)
  have e := b.trans (get (d:=0) List.mem_cons_self) (extra _ same)
  have r := ap (b.mem (b.symm e) (b.refl s)) (extra _ h)
  exact pad (Order.orCases sx l r (of_decide_eq_true rfl) (of_decide_eq_true rfl)
    (of_decide_eq_true rfl)) (by decide)

theorem fixedPoint : FixedPoint := by
  intro n Γ s u x eq ih o a xu
  have A := read ⟨a,small (rankSize ..)⟩
  let P := trace 0 s.succ u.succ
  have B := A.opened
  have C := explain (atEntry B.left B.right.pf) (x:=x.succ) (Force.carry (added P Γ) xu)
  let D := andF (.mem 0 s.succ.succ) (fromChild (Fin.succ (0 : Fin (n+1))) 0 x.succ.succ)
  have G := B.left.push D
  rw [renValid] at G
  let E := andF (entry (Fin.succ (Fin.succ (0 : Fin (n+1)))) 1 0)
    (step x.succ.succ.succ 0)
  have J := G.push E
  rw [renValid] at J
  have j := Force.comp (Force.comp (added P Γ) (added D _)) (added E _)
  have h := Force.carry j ih
  have k := Force.carry j o
  rw [renPrev] at h
  rw [renOrd] at k
  have L := C.opened.right.opened
  have same := prevEq h k (C.opened.left.push E).pf (output J L.left.pf)
  have got := belowChild (x:=x.succ.succ.succ) (((eq.next P).next D).next E)
    k (C.opened.left.push E).pf same L.right.pf
  exact pad (A.elim (C.elim (C.opened.right.elim (done got))) (of_decide_eq_true rfl))
    (by decide)

end Q5Bounds.Frontend.SetProof.Order.Compose.Rho
end
