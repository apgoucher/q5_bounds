import Q5Bounds.Q5.Lower.Frontend.CodeFoundationOpen
import Q5Bounds.Q5.Lower.Frontend.CodeOrderChange

/-! # Progress of agreement from the two history equations -/
noncomputable section
namespace Q5Bounds.Frontend.SetProof.Order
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
open GraphKit.Orders (regularF stepF dep_step dep_triple)

namespace Change
variable {g f t s : Fin n}

private def cell (g b x y : Fin n) :=
  andF ((tripleF g b x y).imp (stepF g b x y)) ((stepF g b x y).imp (tripleF g b x y))

private def row (g b : Fin n) : HF.Formula n :=
  .all (.all (cell g.succ.succ b.succ.succ 1 0))

private theorem cellDepth (g t x y : Fin n) : depth (cell g t x y) ≤ 344 := by
  have a := dep_triple g t x y
  have b := dep_step g t x y
  simp only [cell,depth_and,depth]
  omega

private theorem historyDepth (g s : Fin n) : depth (history g s) ≤ 350 := by
  change depth (HF.Formula.all (.imp (.mem 0 s.succ) (row g.succ 0))) ≤ 350
  have a := cellDepth g.succ.succ.succ (Fin.succ (Fin.succ 0)) 1 0
  simp only [depth,row]
  omega

private theorem pair {p q : HF.Formula n}
    (a : Pf (p :: Γ) q 8226) (b : Pf (q :: Γ) p 8226) (r : depth p ≤ 60) (s : depth q ≤ 60) :
    Pf Γ (andF (p.imp q) (q.imp p)) 8300 := by
  have i : Pf Γ (p.imp q) 8228 := a.impI.enlarge (max_le le_rfl (fits (by rw [depth]; omega))) le_rfl
  have j : Pf Γ (q.imp p) 8228 := b.impI.enlarge (max_le le_rfl (fits (by rw [depth]; omega))) le_rfl
  exact pad (i.andI j (fits (by simp only [depth_and,depth]; omega))) (by decide)

private theorem point (b : Pf Γ (below g f t) 0)
    (u : Pf Γ (cell g t x y) 7) (v : Pf Γ (cell f t x y) 7) :
    Pf Γ (andF ((tripleF g t x y).imp (tripleF f t x y))
      ((tripleF f t x y).imp (tripleF g t x y))) 8300 := by
  have a := fits ((cellDepth g t x y).trans (by decide))
  have c := fits ((cellDepth f t x y).trans (by decide))
  obtain ⟨h,k⟩ := transfer b x y
  let p := tripleF g t x y
  let q := tripleF f t x y
  have r : Pf (p :: Γ) p 0 := get List.mem_cons_self
  have d : Pf (q :: Γ) q 0 := get List.mem_cons_self
  have pq := ap (extra p (v.right c)) (ap (extra p h) (ap (extra p (u.left a)) r))
  have qp := ap (extra q (u.right a)) (ap (extra q k) (ap (extra q (v.left c)) d))
  exact pair pq qp (dep_triple ..) (dep_triple ..)

private theorem cells (h : Pf Γ (row g t) 3) :
    Pf ((Γ.map (rename Fin.succ)).map (rename Fin.succ))
      (cell g.succ.succ t.succ.succ 1 0) 7 := by
  have e := cellDepth g.succ.succ t.succ.succ 1 0
  apply h.fresh.fresh.enlarge _ le_rfl
  simp only [K,price,depth]
  omega

private theorem compareRow (h : Pf Γ (row g t) 3) (k : Pf Γ (row f t) 3)
    (b : Pf Γ (below g f t) 0) : Pf Γ (agrees g f t) 8308 := by
  have d : Pf ((Γ.map (rename Fin.succ)).map (rename Fin.succ))
      (below g.succ.succ f.succ.succ t.succ.succ) 0 :=
    (b.subst Fin.succ).subst Fin.succ
  have z := agreesDepth g f t
  apply (point d (cells h) (cells k)).allI.allI.enlarge _ le_rfl
  simp only [agrees,price,K,depth] at z ⊢
  omega

def progressive (g f s : Fin n) : HF.Formula n :=
  .all (.imp (.mem 0 s.succ) ((below g.succ f.succ 0).imp (agrees g.succ f.succ 0)))

private theorem prior (a : Pf Γ (history g s) 0) :
    Pf (HF.Formula.mem 0 s.succ :: Γ.map (rename Fin.succ)) (row g.succ 0) 3 := by
  have p := fits ((historyDepth g s).trans (by decide))
  have h : Pf (Γ.map (rename Fin.succ))
      ((HF.Formula.mem 0 s.succ).imp (row g.succ 0)) 2 :=
    a.fresh.enlarge (max_le le_rfl p) le_rfl
  exact ap (extra _ h) (get (d:=0) List.mem_cons_self)

theorem progress (a : Pf Γ (history g s) 0) (c : Pf Γ (history f s) 0) :
    Pf Γ (progressive g f s) 8316 := by
  let p := below g.succ f.succ 0
  have b : Pf (p :: HF.Formula.mem 0 s.succ :: Γ.map (rename Fin.succ)) p 0 :=
    get List.mem_cons_self
  have h := compareRow (extra p (prior a)) (extra p (prior c)) b
  have q := agreesDepth g.succ f.succ 0
  have r : depth p ≤ 68 := belowDepth ..
  apply h.impI.impI.allI.enlarge _ le_rfl
  simp only [price,K,depth]
  omega

/-- Bounded membership induction on the regular stage, for the formula
stating that the two graphs have identical triples at a given level. -/
def Induction (Ω : List (HF.Formula 1)) :=
  Pf (base 5 Ω) ((regularF 0).imp ((progressive 1 2 0).imp (below 1 2 0))) (2^224)

private theorem useAgree (h : Pf Γ (below g f s) (2^224+2))
    (i : Pf Γ (stepF f s x y) 0) : Pf Γ (stepF g s x y) (2^224+3) := by
  have d : Pf (below g f s :: Γ) (below g f s) 0 := get List.mem_cons_self
  have c := ap (transfer d x y).2 (extra _ i)
  have z := belowDepth g f s
  have w := dep_step g s x y
  apply (h.cut c).enlarge _ (by decide)
  simp only [price,K,depth]
  omega

private theorem viaInduction {A : HF.Formula n} (α : depth A ≤ 200)
    (r : Pf Γ (A.imp ((progressive g f s).imp (below g f s))) (2^224))
    (x y : Fin n) :
    Pf Γ (A.imp ((history g s).imp ((history f s).imp
      ((stepF f s x y).imp (stepF g s x y))))) (2^225) := by
  let D := stepF f s x y
  let C := history f s
  let B := history g s
  let Δ := D :: C :: B :: A :: Γ
  have j : Pf Δ A 0 := get (.tail _ (.tail _ (.tail _ List.mem_cons_self)))
  have b : Pf Δ B 0 := get (.tail _ (.tail _ List.mem_cons_self))
  have c : Pf Δ C 0 := get (.tail _ List.mem_cons_self)
  have d : Pf Δ D 0 := get List.mem_cons_self
  have e := ap (extra D (extra C (extra B (extra A r)))) j
  have m := useAgree (ap e (progress b c)) d
  have β : depth B ≤ 350 := historyDepth ..
  have γ : depth C ≤ 350 := historyDepth ..
  have δ : depth D ≤ 340 := dep_step ..
  have ε := dep_step g s x y
  apply m.impI.impI.impI.impI.enlarge _ (by decide)
  simp only [price,K,depth]
  omega

theorem changeHistory (r : Induction Ω) :
    Pf (base 5 Ω) ((regularF 0).imp ((history 1 0).imp ((history 2 0).imp
      ((stepF 2 0 3 4).imp (stepF 1 0 3 4))))) (2^225) :=
  viaInduction (s:=0) (g:=1) (f:=2) (by unfold regularF; rw [depth_rename]; exact regularDepth) r 3 4

end Change

open Q5Bounds.Theory (ordinalFormula transitiveFormula)
open GraphKit.Orders (regularF regular)
open Line.Ground (beforeF progressiveF inductionF depth_induction)
open Foundation (close reopenAt)
namespace Change
variable {s t g f : Fin n}

/-- The only free parameters are the stage and the two graphs. -/
def condition : HF.Formula 4 :=
  .imp (.mem 0 1) (agrees 2 3 0)

theorem conditionDepth : depth condition ≤ 67 := by
  have b := agreesDepth (2 : Fin 4) 3 0
  rw [condition,depth,depth]
  omega

def law : HF.Formula 0 := close (inductionF condition)

private def previous (g f s t : Fin n) : HF.Formula n :=
  .all (.imp (.mem 0 t.succ) (.imp (.mem 0 s.succ) (agrees g.succ f.succ 0)))

private def ordinary (g f s : Fin n) : HF.Formula n :=
  .all (.imp (previous g.succ f.succ s.succ 0)
    (.imp (.mem 0 s.succ) (agrees g.succ f.succ 0)))

private theorem progressDepth (g f s : Fin n) :
    depth (progressive g f s) ≤ 72 := by
  have b := agreesDepth g.succ f.succ 0
  have a := belowDepth g.succ f.succ 0
  simp only [progressive,depth]
  omega

private theorem prevDepth (g f s t : Fin n) :
    depth (previous g f s t) ≤ 70 := by
  have b := agreesDepth g.succ f.succ 0
  simp only [previous,depth]
  omega

private theorem project {a b : HF.Formula m} {σ : Fin m → Fin n}
    (h : Pf Γ (rename σ (andF a b)) d) (k : depth (andF a b) ≤ 200) :
    Pf Γ (rename σ a) (d+24) ∧ depth a ≤ 200 := by
  have r := fits ((depth_rename σ (andF a b)).le.trans (k.trans (by decide)))
  rw [Line.rename_and] at r h
  exact ⟨h.left r,by rw [depth_and] at k; omega⟩

private theorem transitiveAt (u : Pf Γ (regularF s) 0) :
    Pf Γ (transitiveFormula s) 48 := by
  obtain ⟨v,r⟩ := project u regularDepth
  exact (project v r).1

private theorem child (h : Pf Γ (.all (.imp (.mem 0 t.succ) (.mem 0 s.succ))) 51)
    (k : Pf Γ (previous g f s t) 0) : Pf Γ (below g f t) 61 := by
  let p := HF.Formula.mem 0 t.succ
  let Δ := p :: Γ.map (rename Fin.succ)
  have u : Pf Δ p 0 := get List.mem_cons_self
  have b : Pf Δ (.mem 0 s.succ) 54 :=
    ap (extra p (h.fresh.enlarge (of_decide_eq_true rfl) le_rfl)) u
  have r := fits ((prevDepth g f s t).trans (by decide))
  have c := ap (ap (extra p (k.fresh.enlarge (max_le le_rfl r) le_rfl)) u) b
  have a := agreesDepth g.succ f.succ 0
  apply c.impI.allI.enlarge _ le_rfl
  simp only [price,depth,K,p]
  omega

private theorem liftProgress (u : Pf Γ (transitiveFormula s) 48) (v : Pf Γ (progressive g f s) 0) :
    Pf Γ (ordinary g f s) 70 := by
  let i := previous g.succ f.succ s.succ 0
  let p := HF.Formula.mem 0 s.succ
  let Δ := p :: i :: Γ.map (rename Fin.succ)
  have s₀ : Pf Δ p 0 := get List.mem_cons_self
  have ih : Pf Δ i 0 := get (.tail _ List.mem_cons_self)
  have a : Pf Δ (.all (.imp (.mem 0 1) (.mem 0 s.succ.succ))) 51 :=
    ap (extra p (extra i (u.fresh.enlarge (of_decide_eq_true rfl) le_rfl))) s₀
  have b := child (g:=g.succ) (f:=f.succ) (s:=s.succ) (t:=0) a ih
  have r := fits ((progressDepth g f s).trans (by decide))
  have h := ap (ap (extra p (extra i (v.fresh.enlarge (max_le le_rfl r) le_rfl))) s₀) b
  have small : depth i ≤ 70 := prevDepth ..
  have z := agreesDepth g.succ f.succ 0
  apply h.impI.impI.allI.enlarge _ le_rfl
  simp only [price,K,p,depth]
  omega

private theorem reopen (a : closedAtInput law ∈ Ω) :
    Pf (base 5 Ω) ((ordinary 1 2 0).imp (below 1 2 0)) 6 := by
  have u : rename (fun _ => Fin.last 5) (closedAtInput law) ∈ base 5 Ω :=
    List.mem_map_of_mem a
  rw [closedAtInput,Line.rename_comp,show ((fun _ : Fin 1 => Fin.last 5) ∘
      (Fin.elim0 : Fin 0 → Fin 1)) = Fin.elim0 from funext fun i => i.elim0] at u
  have r : depth (inductionF condition) + 3 ≤ 2^252 + 32 := by
    rw [depth_induction]
    have t := conditionDepth
    omega
  exact reopenAt (p:=inductionF condition) (three 0 1 2) r u

private theorem discharge {a : HF.Formula n} (r : depth a ≤ 200)
    (tr : ∀ {Δ : List (HF.Formula n)}, Pf Δ a 0 → Pf Δ (transitiveFormula s) 48)
    (h : Pf Γ ((ordinary g f s).imp (below g f s)) 6) :
    Pf Γ (a.imp ((progressive g f s).imp (below g f s))) 75 := by
  let b := progressive g f s
  have v : Pf (b :: a :: Γ) a 0 := get (.tail _ List.mem_cons_self)
  have w : Pf (b :: a :: Γ) b 0 := get List.mem_cons_self
  have j := ap (extra b (extra a h)) (liftProgress (tr v) w)
  have t : depth b ≤ 72 := progressDepth ..
  have z := belowDepth g f s
  apply j.impI.impI.enlarge _ le_rfl
  simp only [price,K,depth]
  omega

theorem ofOrdinary (a : closedAtInput law ∈ Ω) : Induction Ω :=
  pad (discharge (by unfold regularF; rw [depth_rename]; exact regularDepth)
    transitiveAt (reopen a)) (by decide)

/-- The history at an intermediate stage only uses transitivity.
No regularity of that stage is needed. -/
theorem agreeOrdinal (a : closedAtInput law ∈ Ω) :
    Pf (base 5 Ω) ((ordinalFormula 0).imp ((history 1 0).imp
      ((history 2 0).imp (below 1 2 0)))) (2^224) := by
  let A := ordinalFormula (0 : Fin 6)
  let B := history (1 : Fin 6) 0
  let C := history (2 : Fin 6) 0
  let Δ := C :: B :: A :: base 5 Ω
  have z : Pf (base 5 Ω) (A.imp ((progressive 1 2 0).imp (below 1 2 0))) 75 :=
    discharge (of_decide_eq_true rfl)
      (fun h => pad (h.left (of_decide_eq_true rfl)) (by decide)) (reopen a)
  have i : Pf Δ A 0 := get (.tail _ (.tail _ List.mem_cons_self))
  have j : Pf Δ B 0 := get (.tail _ List.mem_cons_self)
  have k : Pf Δ C 0 := get List.mem_cons_self
  have p := ap (ap (extra C (extra B (extra A z))) i) (progress j k)
  have s : depth A ≤ 200 := of_decide_eq_true rfl
  have t : depth B ≤ 350 := historyDepth ..
  have u : depth C ≤ 350 := historyDepth ..
  have v := belowDepth (1 : Fin 6) 2 0
  apply p.impI.impI.impI.enlarge _ (by decide)
  simp only [price,K,depth]; omega

theorem changeOrdinal (a : closedAtInput law ∈ Ω) :
    Pf (base 5 Ω) ((ordinalFormula 0).imp ((history 1 0).imp ((history 2 0).imp
      ((stepF 2 0 3 4).imp (stepF 1 0 3 4))))) (2^225) := by
  refine viaInduction (s:=0) (g:=1) (f:=2) (of_decide_eq_true rfl) ?_ 3 4
  exact pad (discharge (of_decide_eq_true rfl)
    (fun h => pad (h.left (of_decide_eq_true rfl)) (by decide)) (reopen a)) (by decide)

end Change

/-- Composition for three comparisons read from the same regular-stage history. -/
def StepComposition (Ω : List (HF.Formula 1)) :=
  Pf (base 5 Ω) ((regularF 0).imp ((history 1 0).imp ((stepF 1 0 2 3).imp
    ((stepF 1 0 3 3).imp ((stepF 1 0 3 4).imp (stepF 1 0 2 4)))))) (2^225)

theorem fromOrdinary (a : closedAtInput Change.law ∈ Ω) (c : StepComposition Ω) :
    Steps Ω := ⟨Change.changeHistory (Change.ofOrdinary a),c⟩

end Q5Bounds.Frontend.SetProof.Order
end
