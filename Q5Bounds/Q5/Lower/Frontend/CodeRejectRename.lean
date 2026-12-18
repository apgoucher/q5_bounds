import Q5Bounds.Q5.Lower.Frontend.CodeRejectSupport

/-! # Preserving an unused number slot in the set language

Use a variable in the arithmetic context to mark the slot. Arithmetic
binders shift that variable. The auxiliary set binders of operation
graphs shift only the map from arithmetic variables to set slots. -/
noncomputable section
namespace Q5Bounds.Frontend.SetProof.Rejection
open Q5Bounds.Q5.Lower
open LaverWA0 YesMetaZFC.Logic FirstOrder
open Item1SchemaChallenge (sig)
open Item1IntrinsicQuantified (N)
open MatrixEval (E P Arg Op shift)
open MatrixEval.Limited
open SetArithmetic (Slots Symbols rename)

open VonNeumannArithmetic (ex andF)
open private LaverWA0.SetArithmetic.Slots.up from Q5Bounds.Theory.Arithmetic
open private Q5Bounds.Frontend.CodeInduction.Line.rename_comp
  from Q5Bounds.Q5.Lower.Frontend.CodeLineTheory

variable {B : SortContext sig} {n m : Nat} {i : Variable B N} {x y z : Arg B}
  {p q : MatrixEval.Limited.Form B}

private def next (f : Fin n → Fin n) : Fin (n+1) → Fin (n+1) :=
  Fin.cases 0 (Fin.succ ∘ f)

private def Fixed (f : Fin n → Fin n) (p : HF.Formula n) := rename f p = p

section
variable {f : Fin n → Fin n} {a b : HF.Formula n} {u : HF.Formula (n+1)}

private theorem Fixed.arrow (h : Fixed f a) (g : Fixed f b) :
    Fixed f (.imp a b) := congrArg₂ HF.Formula.imp h g

private theorem Fixed.neg (h : Fixed f a) : Fixed f (.imp a .bot) := h.arrow rfl

private theorem Fixed.pair (h : Fixed f a) (g : Fixed f b) :
    Fixed f (andF a b) := (h.arrow g.neg).neg

private theorem Fixed.all (h : Fixed (next f) u) : Fixed f (.all u) :=
  congrArg HF.Formula.all h

private theorem Fixed.some (h : Fixed (next f) u) : Fixed f (ex u) := h.neg.all.neg

private theorem Fixed.named (a : HF.Formula m) (g : Fin m → Fin n)
    (h : f ∘ g = g) : Fixed f (rename g a) := by
  rw [Fixed,Q5Bounds.Frontend.CodeInduction.Line.rename_comp,h]

end

private def Keeps (i : Variable B N) (s : Slots B [] n) (f : Fin n → Fin n) :=
  ∀ j, j ≠ i → f (s.bound j) = s.bound j

private theorem Keeps.up {s : Slots B [] n} {f : Fin n → Fin n} (h : Keeps i s f) :
    Keeps i s.up (next f) := fun j hj => congrArg Fin.succ (h j hj)

private theorem Keeps.bind {s : Slots B [] n} {f : Fin n → Fin n} (h : Keeps i s f) :
    Keeps (.there i) s.bind (next f) := by
  intro j hj
  cases j with
  | here => rfl
  | there j => exact congrArg Fin.succ (h j (fun e => hj (congrArg Variable.there e)))

/-- A term assembled without the specified variable. -/
inductive Safe {B : SortContext sig} (i : Variable B N) : Arg B → Prop where
  | var {j : Variable B N} : j ≠ i → Safe i (.bvar j)
  | zero : Safe i (numeral 0)
  | succ {x : Arg B} : Safe i x → Safe i (MatrixEval.Limited.succ x)
  | sum {x y : Arg B} : Safe i x → Safe i y → Safe i (plus x y)
  | prod {x y : Arg B} : Safe i x → Safe i y → Safe i (times x y)

theorem Safe.shifted (a : Safe i x) : Safe (.there i) (shift x) := by
  induction a with
  | var h => exact .var (fun e => h (Variable.there.inj e))
  | zero => exact .zero
  | succ _ ih => exact .succ ih
  | sum _ _ ih jh => exact .sum ih jh
  | prod _ _ ih jh => exact .prod ih jh

theorem here : Safe (.there i) top := .var (by intro h; cases h)

private theorem Safe.graph (a : Safe i x) (S : Symbols) (s : Slots B [] n)
    (f : Fin n → Fin n) (fix : Keeps i s f) (t : Fin n) (ht : f t = t) :
    Fixed f (SetArithmetic.graph S s t x) := by
  induction a generalizing n with
  | var h =>
    rw [SetArithmetic.graph]
    exact congrArg₂ HF.Formula.eq ht (fix _ h)
  | zero =>
    rw [numeral,SetArithmetic.graph]
    exact Fixed.named _ _ (funext fun _ => ht)
  | succ _ ih =>
    rw [MatrixEval.Limited.succ,SetArithmetic.graph]
    refine Fixed.some ((ih s.up (next f) fix.up 0 rfl).pair (Fixed.named _ _ ?_))
    rw [SetArithmetic.two_map]
    exact congrArg (SetArithmetic.two 0) (congrArg Fin.succ ht)
  | sum _ _ ih jh =>
    rw [plus,SetArithmetic.graph]
    refine Fixed.some (Fixed.some ((ih s.up.up _ fix.up.up 1 rfl).pair
      ((jh s.up.up _ fix.up.up 0 rfl).pair (Fixed.named _ _ ?_))))
    rw [SetArithmetic.three_map]
    exact congrArg (SetArithmetic.three 1 0) (congrArg Fin.succ (congrArg Fin.succ ht))
  | prod _ _ ih jh =>
    rw [times,SetArithmetic.graph]
    refine Fixed.some (Fixed.some ((ih s.up.up _ fix.up.up 1 rfl).pair
      ((jh s.up.up _ fix.up.up 0 rfl).pair (Fixed.named _ _ ?_))))
    rw [SetArithmetic.three_map]
    exact congrArg (SetArithmetic.three 1 0) (congrArg Fin.succ (congrArg Fin.succ ht))

/-- Any renaming fixing all the other slots leaves the translated formula
unchanged, even if the answer slot is identified with another slot. -/
def Stable (i : Variable B N) (p : MatrixEval.Limited.Form B) :=
  ∀ ⦃n : Nat⦄ (S : Symbols) (s : Slots B [] n) (f : Fin n → Fin n),
    (∀ j, j ≠ i → f (s.bound j) = s.bound j) →
    rename f (SetArithmetic.formula S s p) = SetArithmetic.formula S s p

theorem eq (a : Safe i x) (b : Safe i y) : Stable i (.equal x y) := by
  intro n S s f h
  rw [SetArithmetic.formula]
  exact Fixed.some ((a.graph S s.up _ (Keeps.up h) 0 rfl).pair
    (b.graph S s.up _ (Keeps.up h) 0 rfl))

theorem Stable.and (a : Stable i p) (b : Stable i q) : Stable i (p.conj q) := by
  intro n S s f h
  rw [SetArithmetic.formula]
  exact Fixed.pair (a S s f h) (b S s f h)

theorem Stable.neg (a : Stable i p) : Stable i p.neg := by
  intro n S s f h
  rw [SetArithmetic.formula]
  exact Fixed.neg (a S s f h)

theorem Stable.arrow (a : Stable i p) (b : Stable i q) : Stable i (p.imp q) := by
  intro n S s f h
  rw [SetArithmetic.formula]
  exact Fixed.arrow (a S s f h) (b S s f h)

theorem Stable.or (a : Stable i p) (b : Stable i q) : Stable i (p.disj q) := a.neg.arrow b

theorem Stable.both (a : Stable i p) (b : Stable i q) : Stable i (p.iff q) :=
  (a.arrow b).and (b.arrow a)

theorem Stable.exists {p : MatrixEval.Limited.Form (N::B)} (a : Stable (.there i) p) :
    Stable i (.existsE N p) := by
  intro n S s f h
  rw [SetArithmetic.formula]
  exact Fixed.some (Fixed.pair (Fixed.named _ _ rfl) (a S s.bind _ (Keeps.bind h)))

theorem Stable.all {p : MatrixEval.Limited.Form (N::B)} (a : Stable (.there i) p) :
    Stable i (.forallE N p) := by
  intro n S s f h
  rw [SetArithmetic.formula]
  exact Fixed.all (Fixed.arrow (Fixed.named _ _ rfl) (a S s.bind _ (Keeps.bind h)))

theorem lt (a : Safe i x) (b : Safe i y) : Stable i (RawEndpoint.lt x y) :=
  (eq (a.shifted.sum here.succ) b.shifted).exists

theorem exBound {p : MatrixEval.Limited.Form (N::B)} (a : Safe i x)
    (h : Stable (.there i) p) : Stable i (exLt x p) :=
  ((lt here a.shifted).and h).exists

theorem allBound {p : MatrixEval.Limited.Form (N::B)} (a : Safe i x)
    (h : Stable (.there i) p) : Stable i (allLt x p) :=
  ((lt here a.shifted).arrow h).all

theorem op (o : Op) (a : Safe i x) (b : Safe i y) (c : Safe i z) :
    Stable i (operation x y z o) := by
  cases o
  · exact eq (a.sum b) c
  · exact eq (a.prod b) c
  · exact ((lt a b).arrow (eq ((b.prod b).sum a) c)).and
      ((lt a b).neg.arrow (eq (((a.prod a).sum a).sum b) c))

end Q5Bounds.Frontend.SetProof.Rejection
end
