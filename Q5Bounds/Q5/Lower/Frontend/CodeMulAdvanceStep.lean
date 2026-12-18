import Q5Bounds.Q5.Lower.Frontend.CodeMulAdvanceOpen

/-! # Preserving a multiplication step

The addition formula relates the old product a, the fixed argument x,
and the new product b, in this order. Only the entry tests change graph.
-/
noncomputable section
namespace Q5Bounds.Frontend.SetProof.MulAdvance
open Q5Bounds.Q5.Lower
open LaverWA0 VonNeumannArithmetic
open CodeInduction CodeInduction.ForcedFinish
open SetArithmetic (rename)
open GraphKit (depth depth_rename depth_and depth_ex)
open GroundMatrix.Terms.Addition (cap Fact)
open GroundMatrix.Terms.Multiplication (advanceF)
open AddAdvance (Basis Keep successorTest isSuccNumber choose graphDepth succDepth numDepth emptyDepth)
variable {n d e : Nat} {Γ : List (HF.Formula n)} {x y z u v w : Fin n} {p q : HF.Formula n}
open AddSeed
variable {a b c g h i j t : Fin n} {r : HF.Formula n}

open AddAdvance (graph)

def node (g x i a j b : Fin n) : HF.Formula n :=
  andF (entry g i a) (andF (successor i j) (andF (graph a x b) (entry g j b)))

def body (g x i : Fin n) := node (liftSlot g) (liftSlot x) (liftSlot i) 2 1 0
def one (g x i : Fin n) := ex (ex (ex (body g x i)))
def steps (g x y : Fin n) : HF.Formula n :=
  .all (.imp (.mem 0 y.succ) (one g.succ x.succ 0))

theorem nodeDepth (g x i a j b : Fin n) : depth (node g x i a j b) = 85 := by
  simp only [node,depth_and,entryDepth,succDepth,graphDepth]
  rfl

theorem bodyDepth (g x i : Fin n) : depth (body g x i) ≤ 128 :=
  (nodeDepth ..).le.trans (by decide)

theorem oneDepth (g x i : Fin n) : depth (one g x i) = 94 := by
  simp only [one,body,depth_ex,nodeDepth]

theorem stepsDepth (g x y : Fin n) : depth (steps g x y) = 96 := by
  simp only [steps,depth,oneDepth]
  rfl

private theorem assemble (l : Pf Γ (entry h i a) 522) (s : Pf Γ (successor i j) 256)
    (t : Pf Γ (graph a x b) 256) (r : Pf Γ (entry h j b) 522) :
    Pf Γ (node h x i a j b) 594 := by
  have u := t.andI r (by rw [price,depth_and,graphDepth,entryDepth]; decide)
  have z := s.andI u (by simp only [price,depth_and,succDepth,graphDepth,entryDepth]; decide)
  exact l.andI z (by change price (node h x i a j b) ≤ K; rw [price,nodeDepth]; decide)

theorem makeStep (l : Pf Γ (entry h i a) 522) (s : Pf Γ (successor i j) 256)
    (t : Pf Γ (graph a x b) 256) (r : Pf Γ (entry h j b) 522) :
    Pf Γ (one h x i) 630 := by
  refine packThree (u:=body h x i) (d:=594) a j b (bodyDepth ..) ?_
  change Pf Γ (node h x i a j b) 594
  exact assemble l s t r

private theorem replay (k : Keep Γ g h y v)
    (m : Pf Γ (.mem i y) 0) (u : Pf Γ (node g x i a j b) 0) :
    Pf Γ (one h x i) 630 := by
  have z : price (node g x i a j b) ≤ K := by rw [price,nodeDepth]; decide
  have km : price (andF (successor i j) (andF (graph a x b) (entry g j b))) ≤ K :=
    by simp only [price,depth_and,succDepth,graphDepth,entryDepth]; decide
  have kr : price (andF (graph a x b) (entry g j b)) ≤ K :=
    by rw [price,depth_and,graphDepth,entryDepth]; decide
  have d := u.right z
  have r := d.right km
  have s := pad (d.left km) (show 48 ≤ 256 by decide)
  exact makeStep (k.copy (pad (k.asymm m) (by decide)) (pad (u.left z) (by decide))) s
    (pad (r.left kr) (by decide)) (k.copy (k.before m s) (pad (r.right kr) (by decide)))

theorem oldStep (k : Keep Γ g h y v) (m : Pf Γ (.mem i y) 0)
    (u : Pf Γ (one g x i) 128) : Pf Γ (one h x i) 774 := by
  let t := body g x i
  have a := ((k.next (ex (ex t))).next (ex t)).next t
  have b : Pf (scope Γ t) (.mem (liftSlot i) (liftSlot y)) 0 := carry m t
  have d : Pf (scope Γ t) (one (liftSlot h) (liftSlot x) (liftSlot i)) 630 :=
    replay a b (witness Γ t)
  have b' : Pf (scope Γ t) (up (one h x i)) 630 := by
    change Pf _ (one (liftSlot h) (liftSlot x) (liftSlot i)) 630
    exact d
  exact openThree (p:=one h x i) (u:=t) (e:=630) u b' (bodyDepth ..)
    ((oneDepth ..).le.trans (by decide))

/-! # The terminal multiplication step

The new literals are at y and v. An index equal to y receives this final
step by the common congruence theorem at depth 94. Old indices are covered
by the preceding replay lemma.
-/
open SetArithmetic (three)
open AddAdvance (graph Agree congrFull)

private theorem moveLast (a : Env Γ) (t : Pf Γ (one h x y) 630)
    (e : Pf Γ (.eq i y) 0) : Pf Γ (one h x i) 1198 := by
  have d : Agree Γ (three h x y) (three h x i) 5 := by
    refine Fin.cases ?_ (Fin.cases ?_ (Fin.cases ?_ (fun j => j.elim0)))
    · exact ⟨pad (a.refl h) (by decide),pad (a.refl h) (by decide)⟩
    · exact ⟨pad (a.refl x) (by decide),pad (a.refl x) (by decide)⟩
    · exact ⟨a.symm e,pad e (by decide)⟩
  have f := congrFull a (one (0 : Fin 3) 1 2) (by rw [oneDepth]; decide) _ _ d (by decide)
  rw [oneDepth] at f
  have k : Pf Γ (.imp (one h x y) (one h x i)) 1197 := f
  exact ap k t

private theorem atIndex (k : Keep Γ g h y v)
    (s : Pf Γ (successor y v) 256) (old : Pf Γ (steps g x y) 120)
    (last : Pf Γ (one h x y) 630) (m : Pf Γ (.mem i v) 0) :
    Pf Γ (one h x i) 1222 := by
  let p := HF.Formula.mem i y
  let q := HF.Formula.eq i y
  have bound : price (steps g x y) ≤ K := by rw [price,stepsDepth]; decide
  have f : Pf Γ (.imp p (one g x i)) 122 := (old.allE i).enlarge (max_le le_rfl bound) le_rfl
  have u : Pf (p :: Γ) p 0 := get List.mem_cons_self
  have l := oldStep (k.push p) u (pad (ap (extra _ f) u) (by decide))
  have r := moveLast (k.env.push q) (i:=i) (extra q last) (get List.mem_cons_self)
  exact choose (ap (successorTest s i).1 m) l r (of_decide_eq_true rfl) (of_decide_eq_true rfl)
    (by rw [oneDepth]; decide)

theorem extend (k : Keep Γ g h y v) (s : Pf Γ (successor y v) 256)
    (t : Pf Γ (graph c x w) 256) (old : Pf Γ (steps g x y) 120)
    (l : Pf Γ (entry g y c) 128) (r : Pf Γ (entry h v w) 522) :
    Pf Γ (steps h x v) 1228 := by
  have last := makeStep (k.copy (pad k.notSelf (by decide)) l) s t r
  let m := HF.Formula.mem 0 v.succ
  have f := atIndex (i:=0) (x:=x.succ) (k.next m)
    (AddSeed.raise m s) (AddSeed.raise m old) (AddSeed.raise m last) (get List.mem_cons_self)
  apply f.impI.allI.enlarge _ le_rfl
  simp only [price,depth,oneDepth,K,cap]
  exact of_decide_eq_true rfl

end Q5Bounds.Frontend.SetProof.MulAdvance
end
