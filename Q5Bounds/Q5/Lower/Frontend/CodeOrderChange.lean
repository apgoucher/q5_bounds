import Q5Bounds.Q5.Lower.Frontend.CodeOrderCongr

/-! # Changing the history of a step using only agreement below it -/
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
open GraphKit.Orders (regularF stepF dep_step)

variable {p' q' : HF.Formula n} {s g f t : Fin n}

namespace Change

def agrees (g f t : Fin n) : HF.Formula n :=
  let p := tripleF g.succ.succ t.succ.succ 1 0
  let q := tripleF f.succ.succ t.succ.succ 1 0
  .all (.all (andF (p.imp q) (q.imp p)))

def below (g f s : Fin n) : HF.Formula n :=
  .all (.imp (.mem 0 s.succ) (agrees g.succ f.succ 0))

theorem agreesDepth (g f t : Fin n) : depth (agrees g f t) ≤ 66 := by
  have a := GraphKit.Orders.dep_triple g.succ.succ t.succ.succ 1 0
  have b := GraphKit.Orders.dep_triple f.succ.succ t.succ.succ 1 0
  simp only [agrees,depth,depth_and]
  omega

theorem belowDepth (g f s : Fin n) : depth (below g f s) ≤ 68 := by
  have p := agreesDepth g.succ f.succ 0
  simp only [below,depth]
  omega

private theorem lift (a : Pf Γ (agrees g f t) 3) :
    Pf (Γ.map (rename Fin.succ)) (agrees g.succ f.succ t.succ) 3 :=
  a.subst Fin.succ

private theorem specializeTwo {P : HF.Formula (n+2)}
    (a : Pf Γ (.all (.all P)) 3) (x y : Fin n) (h : depth P ≤ 400) :
    Pf Γ (rename (atSlot y) (rename (Fin.cases 0 (Fin.succ ∘ atSlot x)) P)) 7 := by
  have t := a.allE x
  rw [rename] at t
  apply (t.allE y).enlarge _ le_rfl
  simp only [price,depth,depth_rename,K]
  omega

private theorem pairPrice {P Q : HF.Formula n} (h : depth P ≤ 60)
    (k : depth Q ≤ 60) : depth (andF (P.imp Q) (Q.imp P)) ≤ 400 := by
  simp only [depth_and,depth]
  omega

private theorem lookup (a : Pf Γ (agrees g f t) 3) (x y : Fin n) :
    Match Γ (tripleF g t x y) (tripleF f t x y) := by
  intro h k
  let p := tripleF g t x y
  let q := tripleF f t x y
  have b : Pf Γ (andF (p.imp q) (q.imp p)) 7 :=
    specializeTwo a x y (pairPrice (GraphKit.Orders.dep_triple ..) (GraphKit.Orders.dep_triple ..))
  have k' := fits ((pairPrice (P:=p) (Q:=q) (GraphKit.Orders.dep_triple ..)
    (GraphKit.Orders.dep_triple ..)).trans (by decide))
  have le : 31 ≤ 64+12*(depth p + depth q) := Nat.le_trans (by decide : 31 ≤ 64)
    (Nat.le_add_right _ _)
  exact ⟨pad (b.left k') le,
    pad (b.right k') le⟩

open private Q5Bounds.Choice.SetForcing.Term.fireF from Q5Bounds.Choice.TermTest

private theorem fire (a : Pf Γ (agrees g f t) 3) (p r i y : Fin n) :
    Match Γ (Q5Bounds.Choice.SetForcing.Term.fireF g p t r i y)
      (Q5Bounds.Choice.SetForcing.Term.fireF f p t r i y) := by
  apply existsCase
  apply Change.and same
  exact lookup (lift a) r.succ 0

private theorem consistent (a : Pf Γ (agrees g f t) 3) (p q r : Fin n) :
    Match Γ (Term.consistentF g p q t r) (Term.consistentF f p q t r) := by
  have h := lift (lift a)
  have x := fire h p.succ.succ r.succ.succ 1 0
  have y := fire h q.succ.succ r.succ.succ 1 0
  have z := fire (lift h) p.succ.succ.succ r.succ.succ.succ 2 0
  apply Change.all
  apply Change.all
  apply Change.and
  · apply Change.imp x
    apply Change.all
    exact Change.imp z same
  · exact Change.imp y x

private theorem step (a : Pf Γ (below g f s) 0) (x y : Fin n) :
    Match Γ (stepF g s x y) (stepF f s x y) := by
  let Δ := HF.Formula.mem 0 s.succ :: Γ.map (rename Fin.succ)
  have r := fits ((belowDepth g f s).trans (by decide))
  have h : Pf Δ ((HF.Formula.mem 0 s.succ).imp (agrees g.succ f.succ 0)) 2 :=
    extra _ (a.fresh.enlarge (max_le le_rfl r) le_rfl)
  have b := ap h (get (d:=0) List.mem_cons_self)
  have c := consistent (lift b) x.succ.succ y.succ.succ 0
  have d := lookup (lift (lift b)) (Fin.succ 0) 0
  unfold stepF
  apply Change.and same
  apply Change.and same
  apply Change.and same
  apply Change.all
  apply Change.given
  apply Change.imp same
  apply Change.all
  refine Change.imp ?_ c
  apply existsCase
  exact Change.and same d

theorem transfer (a : Pf Γ (below g f s) 0) (x y : Fin n) :
    Pf Γ ((stepF g s x y).imp (stepF f s x y)) 8224 ∧
    Pf Γ ((stepF f s x y).imp (stepF g s x y)) 8224 := by
  have u := dep_step g s x y
  have v := dep_step f s x y
  have h := step a x y (u.trans (by decide)) (v.trans (by decide))
  have c := Nat.add_le_add_left (Nat.mul_le_mul_left 12 (Nat.add_le_add u v)) 64
  exact ⟨pad h.1 c,pad h.2 c⟩

end Change

end Q5Bounds.Frontend.SetProof.Order
end
