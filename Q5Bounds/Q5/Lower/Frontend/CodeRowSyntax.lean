import Q5Bounds.Q5.Lower.Frontend.CodeRowTheory

/-! # Renaming the numerical tests of an active verifier line -/
noncomputable section
namespace Q5Bounds.Frontend.SetProof
open Q5Bounds.Q5.Lower
open LaverWA0 VonNeumannArithmetic
open Q5Bounds.Choice.SetForcing
open CodeInduction
open Source.Forcing Source.Forcing.Arithmetic.Test
open SetArithmetic (rename two three)
open GraphKit (depth depth_and depth_rename)
open private Line.rename_and Line.rename_comp from Q5Bounds.Q5.Lower.Frontend.CodeLineTheory

variable {n m d : Nat} {Γ : List (HF.Formula n)} {s : Fin 6 → Fin n}
open private Line.rename_ex Line.rename_eq Line.rename_number Line.rename_num Line.rename_pair
  Line.rename_or Line.rename_prod from Q5Bounds.Q5.Lower.Frontend.CodeLineTheory

namespace Children
open Definable (pairAt reach head)

private theorem mapSucc (f : Fin n → Fin m) (x y : Fin n) :
    rename f (VonNeumannArithmetic.successor x y) =
      VonNeumannArithmetic.successor (f x) (f y) := rfl

variable {l : Nat}

theorem renameTerm (f : Fin n → Fin m) (t : Definable.Term l) (ρ : Fin l → Fin n)
    (z : Fin n) : rename f (t.compile ρ z) = t.compile (f ∘ ρ) (f z) := by
  induction t generalizing n m with
  | var i => rfl
  | lit k => exact Line.rename_num f z k
  | succ t ih =>
    rw [Definable.Term.compile,Line.rename_ex,Line.rename_and,ih,mapSucc]
    rfl
  | mul a b ih jh =>
    rw [Definable.Term.compile,Line.rename_ex,Line.rename_ex,Line.rename_and,Line.rename_and,
      ih,jh,Line.rename_prod]
    rfl
  | pair a b ih jh =>
    rw [Definable.Term.compile,Line.rename_ex,Line.rename_ex,Line.rename_and,Line.rename_and,
      ih,jh,Line.rename_pair]
    rfl

private theorem liftMap (f : Fin n → Fin m) (ρ : Fin l → Fin n) :
    Fin.cases 0 (Fin.succ ∘ f) ∘ Definable.lift ρ = Definable.lift (f ∘ ρ) :=
  funext (Fin.cases rfl fun _ => rfl)

theorem renameFormula (f : Fin n → Fin m) (p : Definable.Formula l) (ρ : Fin l → Fin n) :
    rename f (p.compile ρ) = p.compile (f ∘ ρ) := by
  induction p generalizing n m with
  | eq a b =>
    rw [Definable.Formula.compile,Line.rename_ex,Line.rename_and,renameTerm,renameTerm]
    rfl
  | lt a b =>
    rw [Definable.Formula.compile,Line.rename_ex,Line.rename_ex,Line.rename_and,Line.rename_and,
      renameTerm,renameTerm]
    rfl
  | and a b ih jh =>
    rw [Definable.Formula.compile,Line.rename_and,ih,jh]
    rfl
  | or a b ih jh =>
    rw [Definable.Formula.compile,Line.rename_or,ih,jh]
    rfl
  | imp a b ih jh =>
    rw [Definable.Formula.compile,rename,ih,jh]
    rfl
  | some p ih =>
    rw [Definable.Formula.compile,Line.rename_ex,Line.rename_and,Line.rename_number,ih,liftMap]
    rfl
  | all p ih =>
    rw [Definable.Formula.compile,rename,rename,Line.rename_number,ih,liftMap]
    rfl

theorem renamePairAt (f : Fin n → Fin m) (p : Definable.Formula 2) (x y : Fin n) :
    rename f (pairAt p x y) = pairAt p (f x) (f y) := by
  rw [pairAt,renameFormula,SetArithmetic.two_map]
  rfl

def witness (D u v i a σ : Fin n) : HF.Formula n :=
  andF (entry D u v) (andF (.imp (VonNeumannArithmetic.number u) .bot)
    (andF (.mem σ u) (andF (pairAt reach v i) (pairAt head i a))))

private theorem renameEntry (f : Fin n → Fin m) (r u v : Fin n) :
    rename f (entry r u v) = entry (f r) (f u) (f v) := rfl

theorem renameWitness (f : Fin n → Fin m) (r u v i a σ : Fin n) :
    rename f (witness r u v i a σ) = witness (f r) (f u) (f v) (f i) (f a) (f σ) := by
  simp only [witness,Line.rename_and,renameEntry,renamePairAt,rename,Line.rename_number]

def body (s : Fin 6 → Fin n) (i a σ : Fin n) :=
  witness (lift (s 3)) 1 0 (lift i) (lift a) (lift σ)

theorem openActive (s : Fin 6 → Fin n) (i a σ : Fin n) :
    active s i a σ = andF (VonNeumannArithmetic.number i)
      (andF (VonNeumannArithmetic.number a) (ex (ex (body s i a σ)))) := by
  change rename (Decoder.four (s 3) i a σ) (andF (VonNeumannArithmetic.number 1)
    (andF (VonNeumannArithmetic.number 2) (ex (ex (witness 2 1 0 3 4 5))))) = _
  rw [Line.rename_and,Line.rename_number,Line.rename_and,Line.rename_number,Line.rename_ex,
    Line.rename_ex,renameWitness]
  rfl

theorem activeDepth (s : Fin 6 → Fin n) (i a σ : Fin n) :
    depth (active s i a σ) ≤ 800 := by
  rw [active,depth_rename]
  exact Line.replayDepth

end Children
end Q5Bounds.Frontend.SetProof
end
