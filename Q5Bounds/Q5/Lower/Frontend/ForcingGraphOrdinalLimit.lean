import Q5Bounds.Q5.Lower.Frontend.ForcingGraphOrdinalGap
import Q5Bounds.Q5.Lower.Frontend.CodeNumberCases

/-! # A regular ordinal cannot be a natural number

The unboundedness clause supplies a point strictly between every
member and the ordinal.  This contradicts the successor law using
only ordinal transitivity and irreflexivity. -/
noncomputable section
namespace Q5Bounds.Frontend.SetProof.Order.Compose.Joint.Simple
open Q5Bounds.Q5.Lower
open LaverWA0 VonNeumannArithmetic
open CodeInduction CodeInduction.ForcedFinish
open Force (Pf K get ap pad carry N)
open SetArithmetic (rename)
open private Line.rename_and from Q5Bounds.Q5.Lower.Frontend.CodeLineTheory
open GraphKit.Orders (regularF)
open Q5Bounds.Theory (ordinalFormula)
variable {n : Nat} {Γ : List (HF.Formula n)} {i j t a : Fin n}

private theorem noIntermediate (e : Inputs Γ)
    (oi : Pf Γ (ordinalFormula i) 512) (s : Pf Γ (successor i j) 48)
    (it : Pf Γ (.mem i t) 24) (tj : Pf Γ (.mem t j) 48) :
    Pf Γ .bot (2^110+100) := by
  have h : Hit Γ (andF ((HF.Formula.mem t j).imp (orF (.mem t i) (.eq t i)))
      ((orF (.mem t i) (.eq t i)).imp (.mem t j))) 50 :=
    (Hit.mk s (of_decide_eq_true rfl)).atSlot t
  have irr := e.irr oi
  let P := HF.Formula.mem t i
  have m : Pf (P :: Γ) P 0 := get List.mem_cons_self
  have u := trans (extra P oi) m (extra P it)
  have no : Pf Γ (N P) (2^110+57) :=
    (done (ap (extra P irr) u)).imp (of_decide_eq_true rfl)
  have eq := ap (h.left.ap tj).pf no
  exact pad (ap irr (ap (e.equality.mem (e.equality.refl i) eq) it)) (by decide)

private theorem denyAt (e : Inputs Γ) (r : Pf Γ (regularF a) 0)
    (s : Pf Γ (successor i j) 48) (x : Pf Γ (.mem i a) 24) :
    Pf Γ (N (.eq j a)) (2^111) := by
  let Q := HF.Formula.eq j a
  have h := Hit.mk r (small (regDepth ..))
  rw [regularF,GraphKit.Orders.regular,Line.rename_and] at h
  have l : Hit Γ (.all (.imp (.mem 0 a.succ)
      (ex (andF (.mem 1 0) (.mem 0 a.succ.succ))))) 72 := h.right.right.left
  let P := andF (HF.Formula.mem i.succ 0) (.mem 0 a.succ)
  have point : Hit (Q :: Γ) (ex P) 75 := ((l.atSlot i).ap x).under Q
  have k := added P (Q :: Γ)
  have eq : Pf (Q :: Γ) Q 0 := get List.mem_cons_self
  have E := (e.map (push Γ Q)).map k
  have rev := E.equality.symm (carry k eq)
  have tj := ap (E.equality.mem (E.equality.refl 0) rev) point.opened.right.pf
  have oi := ordinalDown (ordOfReg (pad r (by decide))) x
  have z := noIntermediate (t:=0) (i:=i.succ) (j:=j.succ) E
    (pad (carry k (extra Q oi)) (by decide)) (carry k (extra Q s))
    point.opened.left.pf (pad tj (by decide))
  exact ((point.elim (p:=.bot) (done z)).imp.raise (by decide)) (of_decide_eq_true rfl)

theorem denySucc (e : Inputs Γ) (r : Pf Γ (regularF a) 0)
    (s : Pf Γ (successor i j) 0) (x : Pf Γ (.mem i a) 0) :
    Pf Γ (N (.eq j a)) (2^111) :=
  denyAt e r (pad s (by decide)) (pad x (by decide))

theorem denyEmpty (e : Inputs Γ) (r : Pf Γ (regularF a) 0) (s : Pf Γ (empty j) 0) :
    Pf Γ (N (.eq j a)) (2^111) := by
  let Q := HF.Formula.eq j a
  have h := Hit.mk r (small (regDepth ..))
  rw [regularF,GraphKit.Orders.regular,Line.rename_and] at h
  let P := HF.Formula.mem 0 a.succ
  have point : Hit (Q :: Γ) (ex P) 48 := h.right.left.under Q
  have k := added P (Q :: Γ)
  have eq : Pf (Q :: Γ) Q 0 := get List.mem_cons_self
  have E := (e.equality.push Q).map k
  have rev := E.symm (carry k eq)
  have tj := ap (E.mem (E.refl 0) rev) point.opened.pf
  have b : Hit (P :: (Q :: Γ).map (rename Fin.succ)) (empty j.succ) 0 :=
    ⟨carry k (extra Q s),of_decide_eq_true rfl⟩
  have z := ap (b.atSlot 0).pf tj
  exact ((point.elim (p:=.bot) (done z)).imp.raise (by decide)) (of_decide_eq_true rfl)

theorem avoid (e : Inputs Γ) (r : Pf Γ (regularF a) 0) (S : Decide.NumberCases.Separate Γ)
    (h : Pf Γ Decide.NumberCases.seed 0) : Pf Γ (N (number a)) (2^112) := by
  let Q := number a
  have b := push Γ Q
  have E := e.map b
  have num : Pf (Q :: Γ) Q 0 := get List.mem_cons_self
  have d := Decide.NumberCases.decompose E.equality (S.map b) (extra Q h) (pad num (by decide))
  let A := empty a
  have k := E.map (push _ A)
  have no := denyEmpty (j:=a) k (extra A (extra Q r)) (get List.mem_cons_self)
  have ng : Pf (Q :: Γ) (N A) (2^111+3) :=
    (done (ap no (k.equality.refl a))).imp (of_decide_eq_true rfl)
  let P := andF (HF.Formula.mem 0 a.succ) (andF (number 0) (successor 0 a.succ))
  have prev : Hit (Q :: Γ) (ex P) (2^111+4) :=
    ⟨ap d ng,of_decide_eq_true rfl⟩
  have j := added P (Q :: Γ)
  have l := E.map j
  have den := denyAt (i:=0) (j:=a.succ) (a:=a.succ) l (carry j (extra Q r))
    prev.opened.right.right.pf prev.opened.left.pf
  have z := ap den (l.equality.refl a.succ)
  exact ((prev.elim (p:=.bot) (done z)).imp.raise (by decide)) (of_decide_eq_true rfl)

end Q5Bounds.Frontend.SetProof.Order.Compose.Joint.Simple
end
