import Q5Bounds.Theory.Arithmetic

/-! A concrete pure-set reading of the numerical consequences. Membership
in every inductive set defines a natural number. Addition and multiplication
use finite Kuratowski-pair graphs, with the second operand as the iteration
length. Extracted from `laver_wa0/VonNeumannArithmetic.lean`. -/
namespace LaverWA0.VonNeumannArithmetic

open SetArithmetic (Symbols Form Holds two three rename)

private def neg {n} (a : Form n) : Form n := .imp a .bot
def andF {n} (a b : Form n) : Form n := neg (.imp a (neg b))
def orF {n} (a b : Form n) : Form n := .imp (neg a) b
private def iffF {n} (a b : Form n) : Form n := andF (.imp a b) (.imp b a)
def ex {n} (a : Form (n+1)) : Form n := neg (.all (neg a))

def empty {n} (a : Fin n) : Form n := .all (neg (.mem 0 a.succ))
def successor {n} (x y : Fin n) : Form n :=
  .all (iffF (.mem 0 y.succ) (orF (.mem 0 x.succ) (.eq 0 x.succ)))

private def inductiveSet {n} (a : Fin n) : Form n :=
  andF (ex (andF (empty 0) (.mem 0 a.succ)))
    (.all (.imp (.mem 0 a.succ) (ex (andF (successor 1 0) (.mem 0 a.succ.succ)))))

def number {n} (x : Fin n) : Form n :=
  .all (.imp (inductiveSet 0) (.mem x.succ 0))

def doubleton {n} (x y p : Fin n) : Form n :=
  .all (iffF (.mem 0 p.succ) (orF (.eq 0 x.succ) (.eq 0 y.succ)))

/-- p={{x},{x,y}}. Singleton and unordered pair are witnesses in this formula. -/
def ordered {n} (x y p : Fin n) : Form n :=
  ex (ex (andF (doubleton x.succ.succ x.succ.succ 1)
    (andF (doubleton x.succ.succ y.succ.succ 0) (doubleton 1 0 p.succ.succ))))

def entry {n} (g x y : Fin n) : Form n :=
  ex (andF (ordered x.succ y.succ 0) (.mem 0 g.succ))

def functional {n} (g : Fin n) : Form n :=
  .all (.all (.all (.imp (entry g.succ.succ.succ 2 1) (.imp (entry g.succ.succ.succ 2 0) (.eq 1 0)))))

private def steps {n} (step : Form 3) (g x y : Fin n) : Form n :=
  .all (.imp (.mem 0 y.succ) (ex (ex (ex
    (andF (entry g.succ.succ.succ.succ 3 2) (andF (successor 3 1)
      (andF (rename (three x.succ.succ.succ.succ 2 0) step) (entry g.succ.succ.succ.succ 1 0))))))))

private def iterate {n} (base : Form 2) (step : Form 3) (x y z : Fin n) : Form n :=
  ex (ex (ex (andF (empty 1) (andF (rename (two x.succ.succ.succ 0) base)
    (andF (entry 2 1 0) (andF (entry 2 y.succ.succ.succ z.succ.succ.succ)
      (andF (functional 2) (steps step 2 x.succ.succ.succ y.succ.succ.succ))))))))

private def arithmetic {n} (base : Form 2) (step : Form 3) (x y z : Fin n) : Form n :=
  andF (number x) (andF (number y) (andF (number z) (iterate base step x y z)))

def plus {n} (x y z : Fin n) : Form n := arithmetic (.eq 0 1) (successor 1 2) x y z
private def times {n} (x y z : Fin n) : Form n := arithmetic (empty 1) (plus 1 0 2) x y z

def symbols : Symbols := ⟨number 0,empty 0,successor 0 1,plus 0 1 2,times 0 1 2⟩

variable {A : Type*} (m : A → A → Prop)

def Empty (a : A) := ∀ u, ¬ m u a
def Doubleton (x y p : A) := ∀ a, m a p ↔ a = x ∨ a = y
def Ordered (x y p : A) := ∃ s t, Doubleton m x x s ∧ Doubleton m x y t ∧ Doubleton m s t p
def Entry (g x y : A) := ∃ p, Ordered m x y p ∧ m p g

theorem eval_and {n} (p q : Form n) (ρ : Fin n → A) :
    Holds m (andF p q) ρ ↔ Holds m p ρ ∧ Holds m q ρ := by change (¬ (_ → ¬ _)) ↔ _; tauto
theorem eval_or {n} (p q : Form n) (ρ : Fin n → A) :
    Holds m (orF p q) ρ ↔ Holds m p ρ ∨ Holds m q ρ := by change (¬ _ → _) ↔ _; tauto
private theorem eval_iff {n} (p q : Form n) (ρ : Fin n → A) :
    Holds m (iffF p q) ρ ↔ (Holds m p ρ ↔ Holds m q ρ) := by
  rw [iffF,eval_and]; exact ⟨fun h => ⟨h.1,h.2⟩,fun h => ⟨h.mp,h.mpr⟩⟩
theorem eval_ex {n} (p : Form (n+1)) (ρ : Fin n → A) :
    Holds m (ex p) ρ ↔ ∃ x, Holds m p (Fin.cases x ρ) := by
  change (¬ ∀ x, True → ¬ Holds m p (Fin.cases x ρ)) ↔ _; simp
theorem eval_all {n} (p : Form (n+1)) (ρ : Fin n → A) :
    Holds m (.all p) ρ ↔ ∀ x, Holds m p (Fin.cases x ρ) := by
  change (∀ x, True → _) ↔ _; simp
theorem eval_imp {n} (p q : Form n) (ρ : Fin n → A) :
    Holds m (.imp p q) ρ ↔ (Holds m p ρ → Holds m q ρ) := Iff.rfl
theorem eval_eq {n} (x y : Fin n) (ρ : Fin n → A) : Holds m (.eq x y) ρ ↔ ρ x = ρ y := Iff.rfl
theorem eval_mem {n} (x y : Fin n) (ρ : Fin n → A) : Holds m (.mem x y) ρ ↔ m (ρ x) (ρ y) := Iff.rfl
theorem eval_empty {n} (x : Fin n) (ρ : Fin n → A) : Holds m (empty x) ρ ↔ Empty m (ρ x) := by
  rw [empty,eval_all]; rfl
theorem eval_doubleton {n} (x y p : Fin n) (ρ : Fin n → A) :
    Holds m (doubleton x y p) ρ ↔ Doubleton m (ρ x) (ρ y) (ρ p) := by
  simp only [doubleton,eval_all,eval_iff,eval_or,eval_mem,eval_eq,Fin.cases_zero,Fin.cases_succ]; rfl
theorem eval_ordered {n} (x y p : Fin n) (ρ : Fin n → A) :
    Holds m (ordered x y p) ρ ↔ Ordered m (ρ x) (ρ y) (ρ p) := by
  simp only [ordered,eval_ex,eval_and,eval_doubleton,Fin.cases_zero,Fin.cases_succ]; rfl
theorem eval_entry {n} (g x y : Fin n) (ρ : Fin n → A) :
    Holds m (entry g x y) ρ ↔ Entry m (ρ g) (ρ x) (ρ y) := by
  simp only [entry,ordered,eval_ex,eval_and,eval_doubleton,eval_mem,Fin.cases_zero,Fin.cases_succ]; rfl

end LaverWA0.VonNeumannArithmetic

namespace LaverWA0.ArithmeticPath
abbrev canonical := VonNeumannArithmetic.symbols
end LaverWA0.ArithmeticPath
