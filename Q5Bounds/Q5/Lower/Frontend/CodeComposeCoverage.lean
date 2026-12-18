import Q5Bounds.Q5.Lower.Frontend.CodeComposeGraph

/-! # Coverage and justification in the hierarchy computation -/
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

def earlier (s : Fin n) := HF.Formula.all (.imp (.mem 0 s.succ) (levelAt 0))

structure Calc (Γ : List (HF.Formula n)) (g s u : Fin n) : Prop where
  ih : Pf Γ (earlier s) 0
  ord : Pf Γ (ordinalFormula s) 0
  recd : Hit Γ (record g s u) 0

theorem Calc.next (k : Calc Γ g s u) (P : HF.Formula (n+1)) :
    Calc (P :: Γ.map (rename Fin.succ)) g.succ s.succ u.succ := by
  have a := Force.carry (added P Γ) k.ih
  rw [earlier,rename,rename,renLevelAt] at a
  exact ⟨a,Force.carry (added P Γ) k.ord,k.recd.push P⟩

theorem Calc.row (k : Calc Γ g s u) : Hit Γ (node g s u) 29 :=
  k.recd.left.rowAt k.recd.right.pf

theorem Calc.before (k : Calc Γ g s u) (a : Pf Γ (.mem t s) 24) :
    Hit Γ (uniform t) 129 := by
  have z := levelAtDepth (0 : Fin (n+1))
  have b := (Hit.mk k.ih (by simp only [earlier,depth]; omega)).atSlot t
  rw [rename,renLevelAt] at b
  exact (b.ap a).ap (ordinalDown k.ord a)

theorem Calc.subset (k : Calc Γ g s u) (a : Pf Γ (.mem t s) 0) :
    Pf Γ (.mem t u) 206 := by
  let P := andF (entry g.succ t.succ 0) (powers u.succ 0)
  have c := k.row.cover a
  have i := (k.recd.left.push P)
  rw [renGood] at i
  have f := levelOf i c.opened.left.pf
  have e := (k.before (pad a (by decide : 0 ≤ 24))).push P
  rw [renUniform] at e
  have b := (e.values f).left
  have j := c.opened.right.atSlot t.succ
  have x := ap j.pf b.pf
  exact c.elim (p:=.mem t u) (done (pad x (by decide : 157 ≤ 158))) (of_decide_eq_true rfl)

theorem subsetOfBounded (h : Hit Γ (uniform t) 129) (a : Pf Γ (level t v) 60)
    (i : Hit Γ (bounded x t) 24) : Pf Γ (sub x v) 266 := by
  let p := HF.Formula.mem 0 x.succ
  have b := h.push p
  have f := Force.carry (added p Γ) a
  rw [renUniform] at b
  rw [renLevel] at f
  have m := memOfIn b f i.fresh.start.pf
  exact pad ((done m).imp.all (of_decide_eq_true rfl)) (of_decide_eq_true rfl)

theorem Calc.ofBound (k : Calc Γ g s u) (a : Pf Γ (.mem t s) 24)
    (i : Hit Γ (bounded x t) 24) : Pf Γ (.mem x u) 315 := by
  let P := andF (entry g.succ t.succ 0) (powers u.succ 0)
  have c := k.row.cover a
  have l := k.recd.left.push P
  rw [renGood] at l
  have e := (k.before a).push P
  rw [renUniform] at e
  have j := i.push P
  rw [renBounded] at j
  have m := subsetOfBounded e (levelOf l c.opened.left.pf) j
  have b := ap (c.opened.right.atSlot x.succ).pf m
  exact c.elim (p:=.mem x u) (done b) (of_decide_eq_true rfl)

theorem Calc.ofLower (k : Calc Γ g s u) (h : Hit Γ (lowerBound x s) 0) :
    Pf Γ (.mem x u) 363 := by
  let P := andF (.mem 0 s.succ) (bounded x.succ 0)
  have a := (k.next P).ofBound h.opened.left.pf h.opened.right
  exact h.elim (p:=.mem x u) (done a) (of_decide_eq_true rfl)

theorem boundedOfSub (a : Pf Γ (level t v) 60) (i : Hit Γ (sub x v) 24) :
    Pf Γ (bounded x t) 102 := by
  let p := HF.Formula.mem 0 x.succ
  have f := Force.carry (added p Γ) a
  rw [renLevel] at f
  have m := inOfMem f i.fresh.start.pf
  exact (done m).imp.all (small (boundedDepth x t))

theorem Hit.bounded (h : Hit Γ (good g) 24) (i : Hit Γ (subsetAt g t x) 24) :
    Pf Γ (Compose.bounded x t) 150 := by
  let P := andF (entry g.succ t.succ 0) (sub x.succ 0)
  have b := h.push P
  rw [renGood] at b
  have m := boundedOfSub (levelOf b i.opened.left.pf) i.opened.right
  refine i.elim (e:=102) ?_ (small (boundedDepth x t))
  rw [renBounded]
  exact done m

theorem lowerOfBound (a : Pf Γ (.mem t s) d) (b : Pf Γ (bounded x t) e) :
    Pf Γ (lowerBound x s) (max d e+36) := by
  have w : Goal Γ (lowerBound x s) (max d e+36) := by
    apply Goal.witness (P:=andF (.mem 0 s.succ) (bounded x.succ 0)) t
    rw [Line.rename_and,renBounded]
    exact (done a).leftRight (done b)
  exact w (small (lowerDepth x s))

theorem Calc.toLower (k : Calc Γ g s u) (a : Pf Γ (.mem x u) 0) :
    Pf Γ (lowerBound x s) 234 := by
  let P := andF (.mem 0 s.succ) (subsetAt g.succ 0 x.succ)
  have j := k.row.justify a
  have h := k.recd.left.push P
  rw [renGood] at h
  have r := lowerOfBound j.opened.left.pf (h.bounded j.opened.right)
  refine j.elim (e:=186) ?_ (small (lowerDepth x s))
  rw [renLower]
  exact done r

end Q5Bounds.Frontend.SetProof.Order.Compose
end
