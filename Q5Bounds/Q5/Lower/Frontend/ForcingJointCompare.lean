import Q5Bounds.Q5.Lower.Frontend.ForcingJointOrdinal

/-! # Comparing an ordinal with an arbitrary second ordinal by inner induction -/

noncomputable section
namespace Q5Bounds.Frontend.SetProof.Order.Compose.Joint.Ordinals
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

private theorem flipGap (k : EqEnv Γ) (h : Pf Γ (gap x y) 112) :
    Pf Γ (gap y x) 123 := by
  let p := N (HF.Formula.mem y x)
  let q := N (HF.Formula.mem x y)
  have u : Pf (q :: p :: Γ) q 0 := get List.mem_cons_self
  have v : Pf (q :: p :: Γ) p 0 := get (.tail _ List.mem_cons_self)
  have t := ((k.push p).push q).symm (ap (ap (extra q (extra p h)) u) v)
  exact (done t).imp.imp (of_decide_eq_true rfl)

private theorem cross (k : EqEnv Γ) (o : Pf Γ (ordinalFormula x) 0)
    (no : Pf Γ (N (.mem y x)) 0) (v : Pf Γ (.mem z x) 0)
    (h : Pf Γ (gap z y) 200) : Pf Γ (.mem z y) 240 := by
  let p := HF.Formula.mem y z
  have u := trans (x:=y) (extra p o) (extra p v) (get (d:=0) List.mem_cons_self)
  have b : Pf Γ (N p) 33 := (done (ap (extra p no) u)).imp (of_decide_eq_true rfl)
  let q := N (HF.Formula.mem z y)
  have eq := ap (ap (extra q h) (get (d:=0) List.mem_cons_self)) (extra q b)
  have e := k.push q
  have hit := ap (e.mem eq (e.refl x)) (extra q v)
  exact (ap (extra q no) hit).impI.classical.enlarge (of_decide_eq_true rfl) (by decide)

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
  have t := z.right.left.atSlot y.succ
  rw [renAgainst] at t
  have cmp := t.ap (carry j oy)
  exact (done (cross (y:=y.succ) (k.map j) m (carry j no) v
    (pad cmp.pf (by decide)))).imp.all (of_decide_eq_true rfl)

private theorem intoLeft (k : EqEnv Γ) (oy : Pf Γ (ordinalFormula y) 0)
    (old : Pf Γ (priorY x y) 0) (no : Pf Γ (N (.mem x y)) 0) :
    Pf Γ (sub y x) 246 := by
  let P := HF.Formula.mem 0 y.succ
  have j := added P Γ
  have v : Pf (P :: Γ.map (rename Fin.succ)) P 0 := get List.mem_cons_self
  have m : Pf (P :: Γ.map (rename Fin.succ)) (ordinalFormula y.succ) 0 := carry j oy
  have l := (Hit.mk old (of_decide_eq_true rfl)).fresh.start
  have t := l.ap (ordinalDown m v)
  have h := flipGap (x:=x.succ) (y:=0) (k.map j) (pad t.pf (by decide))
  exact (done (cross (y:=x.succ) (k.map j) m (carry j no) v
    (pad h (by decide)))).imp.all (of_decide_eq_true rfl)

private theorem noDirection (k : Inputs Γ) (o : Pf Γ (ordinalFormula x) 0)
    (oy : Pf Γ (ordinalFormula y) 0) (old : Pf Γ (priorX x) 0)
    (ih : Pf Γ (priorY x y) 0) (left : Pf Γ (N (.mem x y)) 0)
    (right : Pf Γ (N (.mem y x)) 0) : Pf Γ (.eq x y) 277 := by
  have l := intoRight k.ground.equality o oy old right
  have r := intoLeft k.ground.equality oy ih left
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

end Q5Bounds.Frontend.SetProof.Order.Compose.Joint.Ordinals
end
