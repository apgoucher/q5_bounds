import Q5Bounds.Q5.Lower.Frontend.CodeComposeCompute
import Q5Bounds.Q5.Lower.Frontend.CodeComposeInduction

/-! # Existence of arbitrary cuts from one binary intersection -/
noncomputable section
namespace Q5Bounds.Frontend.SetProof.Order.Compose
open Q5Bounds.Q5.Lower
open LaverWA0 VonNeumannArithmetic
open CodeInduction CodeInduction.ForcedFinish
open GraphKit (depth depth_rename depth_and depth_ex)
open GraphKit.Orders (relationF dep_relation)
open Force (Pf K get ap pad)
open SetArithmetic (rename two three)
open private Line.rename_and Line.rename_ex Line.rename_comp from Q5Bounds.Q5.Lower.Frontend.CodeLineTheory

variable {n m d e : Nat} {Γ : List (HF.Formula n)} {Ω : List (HF.Formula 1)}
  {x y z u v w : Fin n} {p q : HF.Formula n}

open Q5Bounds.Choice.SetForcing
open Q5Bounds.Choice.SetForcing.Certificate (tripleF)
open Q5Bounds.Choice.SetForcing.Term (consistentF)
open GraphKit.Orders (stepF regularF coordinateF inLevelF cutF rawF dep_step
  dep_coord dep_cut dep_raw dep_in dep_triple dep_con)
open Q5Bounds.Theory (ordinalFormula transitiveFormula)
open Line.Ground (beforeF progressiveF inductionF depth_induction)
open Foundation (close reopenAt)
variable {g s t r a b c : Fin n} {Δ : List (HF.Formula m)} {σ : Fin n → Fin m}

theorem regularAt (h : Pf Γ (coordinateF t) 0) : Pf Γ (regularF t) 24 := by
  have a := Hit.mk h (small (dep_coord ..))
  rw [coordinateF,Line.rename_and] at a
  exact a.left.pf

theorem ordOfReg (a : Pf Γ (regularF t) 24) : Pf Γ (ordinalFormula t) 48 := by
  have h := Hit.mk a (small (regDepth ..))
  rw [regularF,GraphKit.Orders.regular,Line.rename_and] at h
  exact h.left.pf

theorem Ground.unif (k : Ground Γ) (a : Pf Γ (coordinateF t) 0) :
    Hit Γ (uniform t) (2^100+3) :=
  k.uniformAt (ordOfReg (regularAt a))

theorem Ground.intersect (k : Ground Γ) (y u : Fin n) :
    Hit Γ (ex (Compose.meet y.succ u.succ 0)) 4 := by
  have h : Hit Γ (closed n intersection) 0 :=
    ⟨get k.meet,by rw [closed,depth_rename,intersectionDepth]; decide⟩
  rw [closed,intersection,rename] at h
  have i := h.atSlot y
  rw [rename,rename] at i
  exact i.atSlot u

theorem levelExists (i : Pf Γ (inLevelF x s) 24)
    (a : Pf Γ (.mem t s) 0) : Hit Γ (ex (level t.succ 0)) 296 := by
  let P := andF (level s.succ 0) (.mem x.succ 0)
  have h : Hit Γ (ex P) 24 := ⟨i,small (dep_in ..)⟩
  have v := levelBelow h.opened.left.pf (t:=t.succ) (Force.carry (added P Γ) a)
  have d : depth (ex (level t.succ 0)) ≤ 430 := by
    have b := levelDepth t.succ 0
    rw [depth_ex]
    omega
  refine ⟨h.elim (e:=248) ?_ d,d⟩
  rw [Line.rename_ex,renLevel]
  exact done v

def belongs (w y t : Fin n) := andF (.mem w y) (inLevelF w t)

theorem renBelongs (σ : Fin n → Fin m) (w y t : Fin n) :
    rename σ (belongs w y t) = belongs (σ w) (σ y) (σ t) := by
  rw [belongs,Line.rename_and,renIn]
  rfl

theorem Hit.point (h : Hit Γ (cutF y t b) d) (w : Fin n) :
    Hit Γ (iffF (.mem w b) (belongs w y t)) (d+2) := by
  have i : Hit Γ (.all (iffF (.mem 0 b.succ) (belongs 0 y.succ t.succ))) d := h
  have j := i.atSlot w
  simp only [iffF,Line.rename_and,rename,renBelongs] at j
  exact j

theorem Hit.was (h : Hit Γ (cutF y t b) d) (i : Pf Γ (.mem w b) e) :
    Hit Γ (belongs w y t) (max (d+26) e+1) := (h.point w).left.ap i

theorem Hit.put (h : Hit Γ (cutF y t b) d) (i : Pf Γ (.mem w y) e)
    (b₀ : Pf Γ (inLevelF w t) e) : Pf Γ (.mem w b) (max (d+26) (e+24)+1) := by
  have f := (h.point w).right
  exact Force.ap f.pf (((done i).leftRight (done b₀)).raise (by omega : max e e + 24 ≤ e+24)
    f.assume.size)

private theorem fromMeet (k : Ground Γ) (a : Pf Γ (coordinateF t) 0)
    (v : Pf Γ (level t u) 0) (m : Hit Γ (meet y u b) 0) :
    Pf Γ (cutF y t b) (2^100+200) := by
  have h := m.fresh.left.start
  have j := m.fresh.right
  let p := HF.Formula.mem 0 b.succ
  let q := belongs 0 y.succ t.succ
  have u := Force.carry (added p Γ) v
  rw [renLevel] at u
  have i := inOfMem u h.right.pf
  have l := (k.unif a).push q
  rw [renUniform] at l
  have z : Hit (q :: Γ.map (rename Fin.succ)) q 0 := by
    have r := dep_in 0 t.succ
    exact ⟨get List.mem_cons_self,by simp only [q,belongs,depth_and,depth]; omega⟩
  have w := Force.carry (added q Γ) v
  rw [renLevel] at w
  have t₀ := memOfIn l w z.right.pf
  have e := ap (extra q j.pf) (((done z.left.pf).leftRight (done t₀)) j.assume.size)
  have f := (((done h.left.pf).leftRight (done i)).imp.leftRight (done e).imp).all
  exact pad (f (small (dep_cut y t b))) (by decide)

private theorem usingLevel (k : Ground Γ) (a : Pf Γ (coordinateF t) 0)
    (v : Pf Γ (level t u) 0) (y : Fin n) :
    Goal Γ (ex (cutF y.succ t.succ 0)) (2^100+260) := by
  have i := k.intersect y u
  let P := meet y.succ u.succ 0
  have l := Force.carry (added P Γ) v
  have r := Force.carry (added P Γ) a
  rw [renLevel] at l
  rw [renCoord] at r
  have c := fromMeet (k.next P) r l i.opened
  refine i.elim (e:=2^100+212) ?_
  rw [Line.rename_ex,renCut]
  apply Goal.witness (P:=cutF y.succ.succ t.succ.succ 0) 0
  rw [renCut]
  exact done c

theorem cut (k : Ground Γ) (i : Pf Γ (inLevelF x s) 24)
    (h : Pf Γ (.mem t s) 0) (a : Pf Γ (coordinateF t) 0) (y : Fin n) :
    Pf Γ (ex (cutF y.succ t.succ 0)) (2^144) := by
  let P := level t.succ 0
  have j := levelExists i h
  have r := Force.carry (added P Γ) a
  rw [renCoord] at r
  have d : depth (ex (cutF y.succ t.succ 0)) ≤ 430 := by
    have b := dep_cut y.succ t.succ 0
    rw [depth_ex]
    omega
  apply pad (d:=2^100+308) _ (by decide)
  refine j.elim (e:=2^100+260) ?_ d
  rw [Line.rename_ex,renCut]
  exact usingLevel (k.next P) r j.opened.pf y.succ

theorem deriveLower (h : Inputs Ω)
    (lower : ∀ {n} {Γ : List (HF.Formula n)} {g x y s t a b : Fin n}, Ground Γ →
      Pf Γ (regularF s) 0 → Pf Γ (stepF g s x y) 0 → Pf Γ (stepF g s y y) 0 →
      Pf Γ (.mem t s) 0 → Pf Γ (coordinateF t) 0 →
      Pf Γ (cutF x t a) 24 → Pf Γ (cutF y t b) 0 →
      Pf Γ (stepF g t a b) (2^180)) :
    StepComposition Ω :=
  deriveFrom h ⟨cut,lower⟩ (levelsOf (source h.levels))

end Q5Bounds.Frontend.SetProof.Order.Compose
end
