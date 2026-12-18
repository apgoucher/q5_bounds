import Q5Bounds.Q5.Lower.Frontend.CodeDecoderUnitSetup

/-! # The two order facts for unpairing a successor

Each comparison uses one predicate with one fixed parameter.
The induction step may concern an arbitrary member of the original
inductive set. Only the final index needs a number proof. -/
noncomputable section
namespace Q5Bounds.Frontend.SetProof.DecoderArithmetic.Unpair
open Q5Bounds.Q5.Lower
open LaverWA0 VonNeumannArithmetic
open CodeInduction
open Source.Forcing.Arithmetic (prodF)
open Source.Forcing.Arithmetic.Test (pairF)
open SetArithmetic (rename two three)
open GraphKit (depth depth_and depth_rename depth_ex)
open private Line.rename_ex Line.rename_and Line.rename_number Line.rename_plus
  Line.rename_prod Line.rename_pair Line.rename_comp
  from Q5Bounds.Q5.Lower.Frontend.CodeLineTheory
open AddSeed
open Values (Data carry closedMap bind room fit num succMap)
open AddAdvance (successorTest sameSucc congrFull)
variable {n m d e : Nat} {Γ : List (HF.Formula n)} {p q : HF.Formula n}
    {Δ : List (HF.Formula m)} {f : Fin n → Fin m}
    {x y z w a b i j t u : Fin n}

def before (a i : Fin n) := orF (.mem a i) (.eq a i)
def after (a i : Fin n) := HF.Formula.all (.imp (successor 0 a.succ)
  (.imp (.mem 0 i.succ) (before a.succ i.succ)))

structure Comparisons (Γ : List (HF.Formula n)) : Prop where
  empty : Order.closed n (Values.sep (before 1 0)) ∈ Γ
  step : Order.closed n (Values.sep (after 1 0)) ∈ Γ

theorem Comparisons.map (h : Comparisons Γ) (v : Force.extend f Γ Δ) : Comparisons Δ :=
  ⟨closedMap v h.empty,closedMap v h.step⟩

theorem shiftSucc (E : Env Γ) (e : Pf Γ (.eq x y) 512) (s : Pf Γ (successor x a) 24) :
    Pf Γ (successor y a) 1100 := by
  have h : AddAdvance.Agree Γ (two x a) (two y a) 520 := by
    refine Fin.cases ?_ (Fin.cases ?_ fun i => i.elim0)
    · exact ⟨pad e (by decide),pad (E.symm e) (by decide)⟩
    exact ⟨pad (E.refl a) (by decide),pad (E.refl a) (by decide)⟩
  have t := congrFull E (successor 0 1) (by decide +kernel) _ _ h (by decide)
  exact pad (ap t s) (by decide +kernel)

private theorem beforeStart (E : Env Γ) (ea : Pf Γ (empty a) 24) (ei : Pf Γ (empty i) 24) :
    Pf Γ (before a i) 320 :=
  pad (right (p:=.mem a i) (E.emptyEq ea ei) (of_decide_eq_true rfl) (of_decide_eq_true rfl)) (of_decide_eq_true rfl)

private theorem beforeStep (s : Pf Γ (successor i j) 24) (h : Pf Γ (before a i) 51) :
    Pf Γ (before a j) 320 := by
  have m := ap (successorTest (pad s (by decide)) a).2 h
  exact pad (left (q:=.eq a j) m (of_decide_eq_true rfl) (of_decide_eq_true rfl)) (of_decide_eq_true rfl)

theorem emptyBelow (A : Data Γ) (C : Comparisons Γ) (ea : Pf Γ (empty a) 24)
    (nx : Pf Γ (number x) 512) (s : Pf Γ (successor x b) 24) : Pf Γ (.mem a b) 1017 := by
  have c : Values.Cases Γ (before 1 0) a 320 := by
    refine ⟨by decide +kernel,?_,?_⟩
    · intro m Δ f k i e
      exact beforeStart (A.map k).basis.env (carry k ea) e
    intro m Δ f k i j t h
    exact beforeStep (a:=f a) t h
  exact ap (successorTest (pad s (by decide)) a).2 (c.induct A.seed C.empty nx)

private theorem afterBase (ei : Pf Γ (empty i) 24) (a : Fin n) : Pf Γ (after a i) 2048 := by
  let p := successor (0 : Fin (n+1)) a.succ
  have h : Pf (p :: Γ.map (rename Fin.succ)) (.imp (.mem 0 i.succ) .bot) 26 :=
    extra _ (ei.fresh.enlarge (of_decide_eq_true rfl) le_rfl)
  let q := before a.succ i.succ
  have t := extra (q.imp .bot) (extra (.mem 0 i.succ) h)
  have u := ap t (extra _ (get (d:=0) List.mem_cons_self))
  exact u.impI.classical.impI.impI.allI.enlarge (of_decide_eq_true rfl) (by decide)

private theorem afterAt (h : Pf Γ (after a i) 51) (s : Pf Γ (successor x a) 24)
    (t : Pf Γ (.mem x i) 0) : Pf Γ (before a i) 55 := by
  have u : Pf Γ (.imp (successor x a) (.imp (.mem x i) (before a i))) 53 :=
    (h.allE x).enlarge (of_decide_eq_true rfl) le_rfl
  exact ap (ap u s) t

private theorem afterMove (E : Env Γ) (h : Pf Γ (after a i) 51)
    (s : Pf Γ (successor i j) 24) (t : Pf Γ (successor x a) 24)
    (l : Pf Γ (.mem x j) 0) : Pf Γ (before a j) 2000 := by
  have alt := ap (successorTest (pad s (by decide)) x).1 l
  have u := afterAt (extra (.mem x i) h) (extra _ t) (get List.mem_cons_self)
  have r := ap (extra (.mem x i) (successorTest (pad s (by decide)) a).2) u
  have f := left (q:=.eq a j) r (of_decide_eq_true rfl) (of_decide_eq_true rfl)
  let p := HF.Formula.eq x i
  have v := shiftSucc (y:=i) (E.push p) (get List.mem_cons_self) (extra _ t)
  have k := sameSucc ((E.push p).push (successor i a)) (get List.mem_cons_self)
    (extra _ (extra _ s))
  have b := right (p:=.mem a j) (k.inlineProof v) (of_decide_eq_true rfl) (of_decide_eq_true rfl)
  exact pad (AddAdvance.choose alt f b (of_decide_eq_true rfl) (of_decide_eq_true rfl) (of_decide_eq_true rfl)) (of_decide_eq_true rfl)

private theorem afterStep (E : Env Γ) (h : Pf Γ (after a i) 51) (s : Pf Γ (successor i j) 24) :
    Pf Γ (after a j) 2048 := by
  let p := successor (0 : Fin (n+1)) a.succ
  let q := HF.Formula.mem 0 j.succ
  have u := afterMove (x:=0) (a:=a.succ) (i:=i.succ) (j:=j.succ) ((E.next p).push q)
    (extra _ (AddSeed.raise p h)) (extra _ (AddSeed.raise p s))
    (get (.tail _ List.mem_cons_self)) (get List.mem_cons_self)
  exact u.impI.impI.allI.enlarge (of_decide_eq_true rfl) (by decide)

theorem successorBelow (A : Data Γ) (C : Comparisons Γ) (s : Pf Γ (successor x a) 24)
    (ny : Pf Γ (number y) 512) (l : Pf Γ (.mem x y) 24) : Pf Γ (before a y) 2748 := by
  have c : Values.Cases Γ (after 1 0) a 2048 := by
    refine ⟨by decide +kernel,?_,?_⟩
    · intro m Δ f k i e
      exact afterBase e (f a)
    intro m Δ f k i j t h
    exact afterStep (a:=f a) (A.map k).basis.env h t
  have b : Pf Γ (after a y) 2744 := c.induct A.seed C.step ny
  have u : Pf Γ (.imp (successor x a) (.imp (.mem x y) (before a y))) 2746 :=
    (b.allE x).enlarge (of_decide_eq_true rfl) le_rfl
  exact ap (ap u s) l

end Q5Bounds.Frontend.SetProof.DecoderArithmetic.Unpair
end
