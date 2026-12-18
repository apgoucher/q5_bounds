import Q5Bounds.Q5.Lower.Frontend.CodeComposeCut

/-! # Preserving the three raw support clauses under a cut -/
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

open Term (rowF hasF)
variable {i j : Fin n}

def typed (w t i y a : Fin n) :=
  andF (rowF w t i y a) (andF (coordinateF t)
    (andF (.mem i t) (andF (inLevelF y t) (inLevelF a t))))

def hasType (w : Fin n) :=
  ex (ex (ex (ex (typed w.succ.succ.succ.succ 3 2 1 0))))

def allTyped (x : Fin n) :=
  HF.Formula.all (.imp (.mem 0 x.succ) (hasType 0))

def rank (x s b : Fin n) :=
  HF.Formula.all (.imp (.mem 0 x.succ) ((inLevelF 0 s.succ).imp (inLevelF 0 b.succ)))

def ranks (x s : Fin n) :=
  ex (andF (.mem 0 s.succ) (rank x.succ s.succ 0))

def allRanks (x : Fin n) :=
  HF.Formula.all ((regularF 0).imp (ranks x.succ 0))

def idx (x s b : Fin n) :=
  HF.Formula.all (.all (.all ((hasF x.succ.succ.succ s.succ.succ.succ 2 1 0).imp
    (.mem 2 b.succ.succ.succ))))

def indices (x s : Fin n) :=
  ex (andF (.mem 0 s.succ) (idx x.succ s.succ 0))

def allIndices (x : Fin n) :=
  HF.Formula.all ((coordinateF 0).imp (indices x.succ 0))

theorem renHas (σ : Fin n → Fin m) (x s i y a : Fin n) :
    rename σ (hasF x s i y a) = hasF (σ x) (σ s) (σ i) (σ y) (σ a) := rfl

theorem renRow (σ : Fin n → Fin m) (w s i y a : Fin n) :
    rename σ (rowF w s i y a) = rowF (σ w) (σ s) (σ i) (σ y) (σ a) := rfl

theorem renRank (σ : Fin n → Fin m) (x s b : Fin n) :
    rename σ (rank x s b) = rank (σ x) (σ s) (σ b) := by
  simp only [rank,rename,renIn]
  rfl

theorem renIdx (σ : Fin n → Fin m) (x s b : Fin n) :
    rename σ (idx x s b) = idx (σ x) (σ s) (σ b) := rfl

theorem rawEq (x : Fin n) :
    raw x = andF (allTyped x) (andF (allRanks x) (allIndices x)) := by
  simp only [raw,rawF,Line.rename_and,Line.rename_ex,rename,renRow,renCoord,
    renIn,renReg,renHas]
  rfl

theorem Hit.fields (h : Hit Γ (raw x) d) :
    Hit Γ (andF (allTyped x) (andF (allRanks x) (allIndices x))) d := by
  rw [rawEq] at h
  exact h

theorem Hit.ranksAt (h : Hit Γ (raw x) d) (i : Pf Γ (regularF t) e) :
    Hit Γ (ranks x t) (max (d+50) e+1) := by
  have a := h.fields.right.left.atSlot t
  simp only [rename,renReg,ranks,Line.rename_ex,Line.rename_and,renRank] at a
  exact a.ap i

theorem Hit.typeAt (h : Hit Γ (raw x) d) (i : Pf Γ (.mem w x) e) :
    Hit Γ (hasType w) (max (d+26) e+1) := by
  have a := h.fields.left.atSlot w
  simp only [rename,hasType,typed,Line.rename_ex,Line.rename_and,renRow,renCoord,renIn] at a
  exact a.ap i

theorem Hit.shiftCut (h : Hit Γ (cutF x t a) d) (f : Force.extend σ Γ Δ) :
    Hit Δ (cutF (σ x) (σ t) (σ a)) d := by
  have b := h.map f
  rw [renCut] at b
  exact b

theorem Hit.shiftRaw (h : Hit Γ (raw x) d) (f : Force.extend σ Γ Δ) :
    Hit Δ (raw (σ x)) d := by
  have b := h.map f
  rw [renRaw] at b
  exact b

theorem Hit.intoHas (h : Hit Γ (cutF x t a) 24) (l : Hit Γ (hasF a c i y w) 0) :
    Pf Γ (hasF x c i y w) 159 := by
  let P := andF (.mem 0 a.succ) (rowF 0 c.succ i.succ y.succ w.succ)
  have z := ((h.shiftCut (added P Γ)).was l.opened.left.pf).left
  have dep : depth (hasF x c i y w) ≤ 430 := of_decide_eq_true rfl
  refine l.elim (e:=111) ?_ dep
  rw [renHas]
  apply Goal.witness (P:=andF (.mem 0 x.succ.succ)
    (rowF 0 c.succ.succ i.succ.succ y.succ.succ w.succ.succ)) 0
  rw [Line.rename_and,renRow]
  exact (done z.pf).leftRight (done l.opened.right.pf)

theorem Hit.innerIdx (h : Hit Γ (cutF x t a) 24) (l : Hit Γ (idx x s b) 24) :
    Goal Γ (idx a s b) 174 := by
  let p := hasF a.succ.succ.succ s.succ.succ.succ 2 1 0
  have f := Force.comp (Force.comp (up Γ) (up _)) (added p _)
  have i := (h.shiftCut f).intoHas (c:=s.succ.succ.succ) (i:=2) (y:=1) (w:=0)
    ⟨get List.mem_cons_self,of_decide_eq_true rfl⟩
  exact (done ((l.fresh.fresh.fresh.under p).ap i).pf).imp.all.all.all

theorem Hit.innerRank (h : Hit Γ (cutF x t a) 24) (l : Hit Γ (rank x s b) 24) :
    Goal Γ (rank a s b) 82 := by
  let p := HF.Formula.mem 0 a.succ
  have u := (h.shiftCut (added p Γ)).was (w:=0) (get (u:=p) (d:=0) List.mem_cons_self)
  exact (done ((l.fresh.under p).ap u.left.pf).pf).imp.all

theorem Hit.keepIdx (h : Hit Γ (cutF x t a) 24) (l : Hit Γ (indices x s) 123) :
    Goal Γ (indices a s) 258 := by
  let P := andF (.mem 0 s.succ) (idx x.succ s.succ 0)
  have z := (h.shiftCut (added P Γ)).innerIdx l.opened.right
  refine l.elim (e:=210) ?_
  rw [indices,Line.rename_ex,Line.rename_and,renIdx]
  apply Goal.witness (P:=andF (.mem 0 s.succ.succ) (idx a.succ.succ s.succ.succ 0)) 0
  rw [Line.rename_and,renIdx]
  exact (done l.opened.left.pf).leftRight z

theorem Hit.keepRank (h : Hit Γ (cutF x t a) 24) (l : Hit Γ (ranks x s) 123) :
    Goal Γ (ranks a s) 171 := by
  let P := andF (.mem 0 s.succ) (rank x.succ s.succ 0)
  have z := (h.shiftCut (added P Γ)).innerRank l.opened.right
  refine l.elim (e:=118) ?_
  rw [ranks,Line.rename_ex,Line.rename_and,renRank]
  apply Goal.witness (P:=andF (.mem 0 s.succ.succ) (rank a.succ.succ s.succ.succ 0)) 0
  rw [Line.rename_and,renRank]
  exact (done l.opened.left.pf).leftRight z

theorem rawCut (h : Hit Γ (cutF x t a) 24) (l : Hit Γ (raw x) 72) :
    Pf Γ (raw a) 312 := by
  have r := l.fields
  let p := HF.Formula.mem 0 a.succ
  have u := (h.shiftCut (added p Γ)).was (w:=0) (get (u:=p) (d:=0) List.mem_cons_self)
  have j := (r.left.fresh.under p).ap u.left.pf
  have b := (h.shiftCut (added (regularF 0) Γ)).keepRank r.right.left.fresh.start
  have c := (h.shiftCut (added (coordinateF 0) Γ)).keepIdx r.right.right.fresh.start
  have i := (done j.pf).imp.all.leftRight (b.imp.all.leftRight c.imp.all)
  have k := small (depthRaw a)
  rw [rawEq] at k ⊢
  exact i k

end Q5Bounds.Frontend.SetProof.Order.Compose
end
