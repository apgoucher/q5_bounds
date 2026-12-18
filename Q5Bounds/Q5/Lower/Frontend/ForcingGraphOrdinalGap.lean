import Q5Bounds.Q5.Lower.Frontend.ForcingGraphOrdinalBase
import Q5Bounds.Q5.Lower.Frontend.ForcingJointCompare

/-! # Comparing ordinals without any rank computation

The inner comparison uses the induction hypothesis at members of the
second argument. Its converse uses the outer hypothesis at members of
the first. If neither ordinal belongs to the other, extensionality now
identifies them.
-/
noncomputable section
namespace Q5Bounds.Frontend.SetProof.Order.Compose.Joint.Simple
open Q5Bounds.Q5.Lower
open LaverWA0 VonNeumannArithmetic
open CodeInduction CodeInduction.ForcedFinish
open GraphKit (depth depth_rename depth_and depth_ex)
open Force (Pf K get ap pad)
open SetArithmetic (rename two three)
open private Line.rename_and Line.rename_ex Line.rename_comp from Q5Bounds.Q5.Lower.Frontend.CodeLineTheory
open GraphKit.Orders (inLevelF dep_in regularF)
open Q5Bounds.Theory (ordinalFormula)
open Force (N carry)
open Line.Ground (beforeF progressiveF inductionF depth_induction)
open Foundation (close reopenAt)
variable {n m d e : Nat} {Γ : List (HF.Formula n)} {Δ : List (HF.Formula m)}
  {x y z t a b c w s : Fin n} {f : Fin n → Fin m} {Ω : List (HF.Formula 1)}
open Ordinals (gap against comparable priorY inner renAgainst)
open private Ordinals.cross Ordinals.intoLeft from Q5Bounds.Q5.Lower.Frontend.ForcingJointCompare

private theorem intoRight (k : EqEnv Γ) (o : Pf Γ (ordinalFormula x) 0)
    (oy : Pf Γ (ordinalFormula y) 0) (old : Pf Γ (priorX x) 0)
    (no : Pf Γ (N (.mem y x)) 0) : Pf Γ (sub x y) 246 := by
  let P := HF.Formula.mem 0 x.succ
  have j := added P Γ
  have h := carry j old
  rw [renPriorX] at h
  have v : Pf (P :: Γ.map (rename Fin.succ)) P 0 := get List.mem_cons_self
  have m : Pf (P :: Γ.map (rename Fin.succ)) (ordinalFormula x.succ) 0 := carry j o
  have z := priorAt h m (y:=0) (pad v (by decide))
  have t := z.right.atSlot y.succ
  rw [renAgainst] at t
  have cmp := t.ap (carry j oy)
  exact (done (Ordinals.cross (y:=y.succ) (k.map j) m (carry j no) v
    (pad cmp.pf (by decide)))).imp.all (of_decide_eq_true rfl)

private theorem noDirection (k : Inputs Γ) (o : Pf Γ (ordinalFormula x) 0)
    (oy : Pf Γ (ordinalFormula y) 0) (old : Pf Γ (priorX x) 0)
    (ih : Pf Γ (priorY x y) 0) (left : Pf Γ (N (.mem x y)) 0)
    (right : Pf Γ (N (.mem y x)) 0) : Pf Γ (.eq x y) 277 := by
  have l := intoRight k.equality o oy old right
  have r := Ordinals.intoLeft k.equality oy ih left
  have e := Decide.CheckUnique.extAt (get (d:=0) k.ext) x y
  have a := (Hit.mk l (of_decide_eq_true rfl)).fresh
  have b := (Hit.mk r (of_decide_eq_true rfl)).fresh
  exact ap e (((done a.pf).leftRight (done b.pf)).all (of_decide_eq_true rfl))

private theorem compareAt (k : Inputs Γ) (old : Pf Γ (priorX x) 0)
    (o : Pf Γ (ordinalFormula x) 0) (ih : Pf Γ (priorY x y) 0) :
    Goal Γ (against x y) 283 := by
  let A := ordinalFormula y
  let B := N (HF.Formula.mem x y)
  let C := N (HF.Formula.mem y x)
  let D := C :: B :: A :: Γ
  have u : Force.extend id Γ D := Force.comp (push _ A) (Force.comp (push _ B) (push _ C))
  have j : Pf D A 0 := get (.tail _ (.tail _ List.mem_cons_self))
  have l : Pf D B 0 := get (.tail _ List.mem_cons_self)
  have r : Pf D C 0 := get List.mem_cons_self
  have s := noDirection (k.map u) (extra C (extra B (extra A o))) j
    (extra C (extra B (extra A old))) (extra C (extra B (extra A ih))) l r
  exact (done s).imp.imp.imp

theorem innerAll (k : Inputs Γ) (old : Pf Γ (priorX x) 0)
    (o : Pf Γ (ordinalFormula x) 0) : Pf Γ (comparable x) 290 := by
  let P := priorY x.succ 0
  have j := added P Γ
  have h := carry j old
  rw [renPriorX] at h
  have v := compareAt (y:=0) (k.map j) h (carry j o) (get List.mem_cons_self)
  have z : Pf Γ (.all ((priorY x.succ 0).imp (against x.succ 0))) 289 :=
    v.imp.all (of_decide_eq_true rfl)
  have e := reopenAt (p:=inductionF inner) (fun _ => x) (by decide) k.right
  simp only [inductionF,progressiveF,beforeF,inner,rename,renAgainst] at e
  exact ap e z

private theorem noLoop (ih : Pf Γ (priorX x) 0)
    (o : Pf Γ (ordinalFormula x) 0) : Goal Γ (N (.mem x x)) 156 := by
  let P := HF.Formula.mem x x
  have u : Pf (P :: Γ) P 0 := get List.mem_cons_self
  have v := (priorAt (extra P ih) (extra P o) (pad u (by decide))).left
  exact (done (ap v.pf u)).imp

private theorem advance (k : Inputs Γ) (ih : Pf Γ (priorX x) 0) :
    Goal Γ (claim x) (2^100+256) := by
  let P := ordinalFormula x
  have u : Pf (P :: Γ) P 0 := get List.mem_cons_self
  have j := k.map (push Γ P)
  have m := extra P ih
  have r := (noLoop m u).leftRight (done (innerAll j m u))
  exact r.imp.raise (by decide)

theorem allOrdinals (k : Inputs Γ) : Pf Γ (.all (claim 0)) (2^110) := by
  let P := priorX (0 : Fin (n+1))
  have v := advance (x:=0) (k.map (added P Γ)) (get List.mem_cons_self)
  have h := claimDepth (0 : Fin (n+1))
  have i := priorDepth (0 : Fin (n+1))
  have z : Pf Γ (.all ((priorX 0).imp (claim 0))) (2^100+262) :=
    v.imp.all (by simp only [P,depth]; omega)
  have a : Pf Γ (closed n (inductionF outer)) 0 := get k.left
  simp only [closed,inductionF,progressiveF,beforeF,outer,rename,renClaim] at a
  have b : Pf Γ ((HF.Formula.all ((priorX 0).imp (claim 0))).imp (.all (claim 0))) 0 := a
  exact pad (ap b z) (by decide)

theorem Inputs.atOrdinal (k : Inputs Γ) (o : Pf Γ (ordinalFormula x) 512) :
    Hit Γ (andF (N (.mem x x)) (comparable x)) (2^110+3) := by
  have h := claimDepth (0 : Fin (n+1))
  have u := (Hit.mk (allOrdinals k) (by rw [depth]; omega)).atSlot x
  rw [renClaim] at u
  exact u.ap o

theorem Inputs.compare (k : Inputs Γ) (ox : Pf Γ (ordinalFormula x) 512)
    (oy : Pf Γ (ordinalFormula y) 512) : Pf Γ (gap x y) (2^110+54) := by
  have h := (k.atOrdinal ox).right.atSlot y
  rw [renAgainst] at h
  exact pad (h.ap oy).pf (by decide)

theorem Inputs.irr (k : Inputs Γ) (ox : Pf Γ (ordinalFormula x) 512) :
    Pf Γ (N (.mem x x)) (2^110+54) := by
  exact pad (k.atOrdinal ox).left.pf (by decide)

end Q5Bounds.Frontend.SetProof.Order.Compose.Joint.Simple
end
