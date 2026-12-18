import Q5Bounds.Q5.Lower.Frontend.CodeInduction
import Q5Bounds.Q5.Lower.Frontend.CodeLineInvariant
import Q5Bounds.Q5.Lower.Frontend.CodeLocalPattern

/-! # Substitution in the guarded encoding of a theory node -/
noncomputable section
namespace Q5Bounds.Frontend.CodeInduction.Line
open Q5Bounds.Q5.Lower
open LaverWA0 YesMetaZFC.Logic YesMetaZFC.Logic.FirstOrder
open CutoffCompactness ScopeCalculus MoveLive
open Source.Forcing.Arithmetic (prodF)
open Source.Forcing.Arithmetic.Test
open Source.Forcing.Realize.Critical.Local (substAmbient ambientRename)
open GraphKit (ambient ambientPattern)
open RawAccessibleNames (guard)
open VonNeumannArithmetic
open SetArithmetic (two rename)

variable {F : Ctx} {Γ : Assumptions F} {n m k d : Nat}

theorem read_ambient (p : HF.Formula n) (ρ : Fin n → Raw F) :
    read p ρ = ambient p ρ := by
  erw [read,ambientPattern,substAmbient]
  exact congrArg (ambient p) (funext (ScopeTransfer.lookup n ρ))

theorem read_rename (p : HF.Formula n) (f : Fin n → Fin m) (ρ : Fin m → Raw F) :
    read (rename f p) ρ = read p (ρ ∘ f) := by
  rw [read_ambient,ambientRename,read_ambient]

private theorem read_imp (p q : HF.Formula n) (ρ : Fin n → Raw F) :
    read (.imp p q) ρ = (read p ρ).imp (read q ρ) := rfl

private theorem drop (x y : Raw F) :
    (x.weakenFree Kind.raw).substituteMapped VariableSubstitution.boundId
      (VariableSubstitution.instantiateFreeTop y) = x := by
  simp only [Term.weakenFree,Renaming.weakenFree,Renaming.free,Term.rename]
  rw [← Term.substituteMapped_of_renaming,Term.substituteMapped_comp]
  exact Term.substituteMapped_id x

private def atTop (p : HF.Formula (n+1)) (ρ : Fin n → Raw F) : Form (.raw :: F) :=
  (guard top).imp (ambient p (Fin.cases top fun j => (ρ j).weakenFree Kind.raw))

private theorem atTop_eq (p : HF.Formula (n+1)) (ρ : Fin n → Raw F) (x : Raw F) :
    (atTop p ρ).instantiateFreeTop x = (guard x).imp (read p (Fin.cases x ρ)) := by
  rw [read_ambient]
  let τ : Actual (.raw :: F) F := VariableSubstitution.instantiateFreeTop x
  let v : Fin (n+1) → Raw (.raw :: F) := Fin.cases top fun j => (ρ j).weakenFree Kind.raw
  refine congrArg₂ Formula.imp (subst_guard top τ) ((substAmbient p v τ).trans ?_)
  apply congrArg (ambient p)
  exact funext (Fin.cases rfl fun j => drop (ρ j) x)

private theorem rename_and (f : Fin n → Fin m) (p q : HF.Formula n) :
    rename f (andF p q) = andF (rename f p) (rename f q) := rfl

private theorem rename_ex (f : Fin n → Fin m) (p : HF.Formula (n+1)) :
    rename f (ex p) = ex (rename (Fin.cases 0 (Fin.succ ∘ f)) p) := rfl

private theorem rename_num (f : Fin n → Fin m) (x : Fin n) (j : Nat) :
    rename f (numeralF x j) = numeralF (f x) j := by
  induction j generalizing n m with
  | zero => rw [numeralF,numeralF]; rfl
  | succ j ih =>
    rw [numeralF,numeralF,rename_ex,rename_and,ih]
    rfl

private theorem rename_comp {l : Nat} (p : HF.Formula l) (f : Fin n → Fin m)
    (g : Fin l → Fin n) : rename f (rename g p) = rename (f ∘ g) p := by
  induction p generalizing m n with
  | bot | eq | mem => rfl
  | imp p q a b => exact congrArg₂ HF.Formula.imp (a ..) (b ..)
  | all p ih =>
    rw [rename,rename,rename,ih]
    congr 2
    funext i
    exact Fin.cases rfl (fun _ => rfl) i

private theorem rename_prod (f : Fin n → Fin m) (x y z : Fin n) :
    rename f (prodF x y z) = prodF (f x) (f y) (f z) := by
  rw [prodF,rename_comp,SetArithmetic.three_map,prodF]

set_option maxRecDepth 4096 in
private theorem rename_plus (f : Fin n → Fin m) (x y z : Fin n) :
    rename f (plus x y z) = plus (f x) (f y) (f z) := rfl

private theorem rename_or (f : Fin n → Fin m) (p q : HF.Formula n) :
    rename f (orF p q) = orF (rename f p) (rename f q) := rfl

private theorem rename_pair (f : Fin n → Fin m) (x y z : Fin n) :
    rename f (pairF x y z) = pairF (f x) (f y) (f z) := by
  simp only [pairF,rename_or,rename_and,rename_ex,rename_prod,rename_plus]
  rfl

private theorem rename_number (f : Fin n → Fin m) (x : Fin n) :
    rename f (VonNeumannArithmetic.number x) = VonNeumannArithmetic.number (f x) := rfl

private theorem rename_eq (f : Fin n → Fin m) (x y : Fin n) :
    rename f (.eq x y) = .eq (f x) (f y) := rfl

private theorem encoded :
    theoryNode.compile (fun _ => (2 : Fin 5)) =
      rename (fun _ => (2 : Fin 5)) (theoryNode.compile (fun _ => (0 : Fin 1))) := by
  simp only [theoryNode,Definable.Formula.compile,Definable.Term.compile,
    rename_ex,rename_and,rename_eq,rename_number,rename_pair,rename_num]
  rfl

end Q5Bounds.Frontend.CodeInduction.Line
end
