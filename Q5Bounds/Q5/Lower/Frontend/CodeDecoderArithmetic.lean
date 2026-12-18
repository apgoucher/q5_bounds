import Q5Bounds.Q5.Lower.Frontend.CodeRowSyntax

/-! # Compiling evaluations to ordinary decoder deductions

The inputs are deductions of the primitive graph rows in a common
scope. Name the output of every subexpression in that scope. Variables
need a literal equality and constants need the numeral predicate.
For a binary operation introduce its two input variables using their
names. Both child derivations are reusable without shifting their
heights, because instantiating the two compiled binders restores the
original slot map. This costs two conjunctions and two existential
introductions above the larger height. A successor uses one of each.
A comparison either uses one common output or two outputs with a
membership fact. A numerical existential requires a number guard.

Propagate the rank bound down from the final compiled formula. This
works for an arbitrary budget and does not assume any set axioms.
-/

noncomputable section
namespace Q5Bounds.Frontend.SetProof.DecoderArithmetic
open Q5Bounds.Q5.Lower
open LaverWA0 VonNeumannArithmetic
open CodeInduction
open Source.Forcing.Arithmetic (prodF)
open Source.Forcing.Arithmetic.Test (numeralF pairF)
open Source.Forcing.Arithmetic.Test.Definable (Term Formula lift up)
open SetArithmetic (rename two)
open GraphKit (depth depth_and depth_rename depth_ex)
open private Line.rename_ex Line.rename_and Line.rename_prod Line.rename_pair Line.rename_comp
  Line.rename_number from Q5Bounds.Q5.Lower.Frontend.CodeLineTheory

variable {n m k d e : Nat} {Γ : List (HF.Formula n)}
    {ρ : Fin m → Fin n} {x y z : Fin n} {s t : Term m}
    {p q : HF.Formula n}

/-- A single price check at the outside pays for every introduction. -/
def Build (Γ : List (HF.Formula n)) (p : HF.Formula n) (k d : Nat) : Prop :=
  price p ≤ k → Deriv Γ p k d

theorem done (h : Deriv Γ p k d) : Build Γ p k d := fun _ => h

theorem Build.and (a : Build Γ p k d) (b : Build Γ q k e) :
    Build Γ (andF p q) k (max d e+24) := by
  intro h
  have u := h
  rw [price,depth_and] at u
  exact (a (by unfold price; omega)).andI (b (by unfold price; omega)) h

theorem Build.one {P : HF.Formula (n+1)} (x : Fin n)
    (a : Build Γ (rename (atSlot x) P) k d) : Build Γ (ex P) k (d+12) := by
  intro h
  apply Deriv.exI x _ h
  apply a
  rw [price,depth_rename]
  rw [price,depth_ex] at h
  omega

theorem Build.two {P : HF.Formula (n+2)} (x y : Fin n)
    (a : Build Γ (rename (Fin.cases y (Fin.cases x id)) P) k d) :
    Build Γ (ex (ex P)) k (d+24) := by
  apply Build.one x
  rw [Line.rename_ex]
  apply Build.one y
  rw [Line.rename_comp]
  have eq : atSlot y ∘ Fin.cases 0 (Fin.succ ∘ atSlot x) =
      Fin.cases y (Fin.cases x id) := funext (Fin.cases rfl fun _ => rfl)
  rw [eq]
  exact a

def cost : Term m → Nat
  | .var _ | .lit _ => 0
  | .succ x => cost x + 36
  | .mul x y | .pair x y => max (cost x) (cost y) + 72

/-- An evaluation with all its intermediate values named in the current scope. -/
inductive Trace (Γ : List (HF.Formula n)) (ρ : Fin m → Fin n) (k d : Nat) :
    Term m → Fin n → Prop where
  | var {z : Fin n} (i : Fin m) (h : Deriv Γ (.eq z (ρ i)) k d) : Trace Γ ρ k d (.var i) z
  | lit {z : Fin n} (j : Nat) (h : Deriv Γ (numeralF z j) k d) : Trace Γ ρ k d (.lit j) z
  | succ {x : Fin n} {s : Term m} {z : Fin n} (a : Trace Γ ρ k d s x) (h : Deriv Γ (successor x z) k d) :
      Trace Γ ρ k d (.succ s) z
  | mul {x : Fin n} {s : Term m} {y : Fin n} {t : Term m} {z : Fin n}
      (a : Trace Γ ρ k d s x) (b : Trace Γ ρ k d t y) (h : Deriv Γ (prodF x y z) k d) :
      Trace Γ ρ k d (.mul s t) z
  | pair {x : Fin n} {s : Term m} {y : Fin n} {t : Term m} {z : Fin n}
      (a : Trace Γ ρ k d s x) (b : Trace Γ ρ k d t y) (h : Deriv Γ (pairF x y z) k d) :
      Trace Γ ρ k d (.pair s t) z

private theorem rows (a : Build Γ p k (d+e)) {r : HF.Formula n} {j : Nat}
    (b : Build Γ q k (d+j)) (c : Deriv Γ r k d) :
    Build Γ (andF p (andF q r)) k (d+max e j+48) :=
  fun sm => (a.and (b.and (done c)) sm).enlarge le_rfl (by omega)

theorem Trace.graph (a : Trace Γ ρ k d t z) :
    Build Γ (t.compile ρ z) k (d+cost t) := by
  induction a with
  | var i a => exact done a
  | lit i a => exact done a
  | @succ x s z _ h ih =>
    rw [Term.compile,cost,← Nat.add_assoc]
    apply Build.one (P:=_) x
    rw [Line.rename_and,Children.renameTerm]
    exact fun sm => (ih.and (done h) sm).enlarge le_rfl (by omega)
  | @mul x s y t z _ _ h ih jh =>
    rw [Term.compile,cost,← Nat.add_assoc]
    apply Build.two x y
    rw [Line.rename_and,Line.rename_and,Children.renameTerm,Children.renameTerm,Line.rename_prod]
    exact rows ih jh h
  | @pair x s y t z _ _ h ih jh =>
    rw [Term.compile,cost,← Nat.add_assoc]
    apply Build.two x y
    rw [Line.rename_and,Line.rename_and,Children.renameTerm,Children.renameTerm,Line.rename_pair]
    exact rows ih jh h

theorem Trace.equal (a : Trace Γ ρ k d s z) (b : Trace Γ ρ k d t z) :
    Build Γ ((Formula.eq s t).compile ρ) k (d+max (cost s) (cost t)+36) := by
  rw [Formula.compile]
  apply Build.one z
  rw [Line.rename_and,Children.renameTerm,Children.renameTerm]
  exact fun sm => (a.graph.and b.graph sm).enlarge le_rfl (by omega)

theorem Trace.less (a : Trace Γ ρ k d s x) (b : Trace Γ ρ k d t y)
    (h : Deriv Γ (.mem x y) k d) :
    Build Γ ((Formula.lt s t).compile ρ) k (d+max (cost s) (cost t)+72) := by
  rw [Formula.compile]
  apply Build.two x y
  rw [Line.rename_and,Line.rename_and,Children.renameTerm,Children.renameTerm]
  exact rows a.graph b.graph h

theorem choose {f : Formula (m+1)} (ρ : Fin m → Fin n) (h : Deriv Γ (number x) k d)
    (a : Build Γ (f.compile (Fin.cases x ρ)) k e) :
    Build Γ ((Formula.some f).compile ρ) k (max d e+36) := by
  rw [Formula.compile]
  apply Build.one x
  have eq : atSlot x ∘ lift ρ = Fin.cases x ρ := funext (Fin.cases rfl fun _ => rfl)
  rw [Line.rename_and,Line.rename_number,Children.renameFormula,eq]
  exact (done h).and a

end Q5Bounds.Frontend.SetProof.DecoderArithmetic
end
