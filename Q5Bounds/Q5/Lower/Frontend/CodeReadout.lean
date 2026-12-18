import Q5Bounds.Q5.Lower.Frontend.CodeChecks
import Q5Bounds.Q5.Lower.Frontend.Domain
import Q5Bounds.Q5.Lower.Frontend.CodeInput

/-! # Returning an arithmetic witness after opening the graph and proof code

Use the bound variable layout of the actual evaluation test. The output and
search bound are supplied after the free assignment to the input context.
-/
noncomputable section
namespace Q5Bounds.Frontend.Source.Forcing.Realize.Critical.CodeReadout
open Q5Bounds.Q5 Q5Bounds.Q5.Lower
open LaverWA0 YesMetaZFC.Logic YesMetaZFC.Logic.FirstOrder
open CutoffCompactness ScopeCalculus MoveLive
open Uniform (inputScope)
open MatrixEval (P)
open private underSetup atOutput result from Q5Bounds.Q5.Lower.Frontend.Uniform
open private rank_atOutput rank_instantiate from Q5Bounds.Q5.Lower.Frontend.UniformRank

variable {F G B : Ctx} {Γ : Assumptions F} {k d : Nat}
abbrev Num (F : Ctx) := Expr F .num

/-- Plug numerical terms for the bound variables of a closed template. -/
def plug (p : Formula language B []) (a : Actual B F) : Form F :=
  p.substituteMapped a VariableSubstitution.empty

theorem rank_plug (p : Formula language B []) (a : Actual B F) :
    formulaRank (plug p a) = formulaRank p := formulaRank_subst p (.map a VariableSubstitution.empty)

private theorem erase {s : Kind} (x : Expr F s) (y : Num F) :
    (x.weakenBound Kind.num).substituteMapped
      (VariableSubstitution.instantiateTop y) VariableSubstitution.freeId = x := by
  induction x using Term.rec (motive_2 := fun k (a : Arguments language [] F k) =>
    (a.weakenBound Kind.num).substituteMapped
      (VariableSubstitution.instantiateTop y) VariableSubstitution.freeId = a) with
  | bvar i => cases i
  | fvar => rfl
  | app f a ih => exact congrArg (Term.app f) ih
  | nil => rfl
  | cons x a ih jh => exact congrArg₂ Arguments.cons ih jh

private theorem dropNames (b : Uniform.Table) (a : Actual [.num,.num,.num] F)
    (σ : Actual G F) : (underSetup b G).substituteMapped a σ = plug b a := by
  induction G with
  | nil =>
    have g : (σ : Actual [] F) = (VariableSubstitution.empty : Actual [] F) := by funext i x; cases x
    rw [g]; rfl
  | cons i G ih =>
    have r : (VariableRenaming.lift (VariableRenaming.lift
        (VariableRenaming.lift VariableRenaming.id)) :
        VariableRenaming ([.num,.num,.num] : Ctx) [.num,.num,.num]) =
        (VariableRenaming.id : VariableRenaming ([.num,.num,.num] : Ctx) [.num,.num,.num]) := by
      funext s x
      cases x with
      | here => rfl
      | there x => cases x with
        | here => rfl
        | there x => cases x with
          | here => rfl
          | there x => cases x
    rw [underSetup,r,← Formula.substituteMapped_of_renaming,Formula.substituteMapped_comp]
    exact ih (fun x => σ (.there x))

def args (L n z : Num F) : Actual [.num,.num,.num] F :=
  VariableSubstitution.cons L (VariableSubstitution.cons n
    (VariableSubstitution.cons z VariableSubstitution.empty))

private def requested (b : Uniform.Table) (σ : Actual inputScope F) :
    Formula language [.num,.num] F :=
  (Uniform.atInput b).substituteFree (VariableSubstitution.weakenBound (σ:=language) Kind.num
    (VariableSubstitution.weakenBound (σ:=language) Kind.num σ))

private theorem price (b : Uniform.Table) (σ : Actual inputScope F) :
    formulaRank (requested b σ) = formulaRank b :=
  (formulaRank_subst (Uniform.atInput b) (.free_map (VariableSubstitution.weakenBound (σ:=language) Kind.num (VariableSubstitution.weakenBound (σ:=language) Kind.num σ)))).trans (Uniform.rank_atInput b)

private theorem actual (b : Uniform.Table) (σ : Actual inputScope F) (n L : Num F) :
    (atOutput (requested b σ) n).instantiateTop L = plug b (args L n (σ .here)) := by
  simp only [Formula.instantiateTop,Substitution.instantiateTop,Formula.substitute,
    atOutput,requested,Uniform.atInput,Formula.substituteFree,Substitution.free_map,
    Formula.substituteMapped_comp,dropNames]
  congr 1
  funext i x
  cases x with
  | here => rfl
  | there x => cases x with
    | here => exact erase n L
    | there x => cases x with
      | here =>
        change ((((σ .here).weakenBound Kind.num).weakenBound Kind.num).substituteMapped
          (VariableSubstitution.liftBound (σ := language) Kind.num (VariableSubstitution.instantiateTop n))
          (VariableSubstitution.weakenBound (σ := language) Kind.num VariableSubstitution.freeId)).substituteMapped
          (VariableSubstitution.instantiateTop L) VariableSubstitution.freeId = σ .here
        rw [Term.substituteMapped_weakenBound, erase, erase]
      | there x => cases x

private def restriction (σ : Actual inputScope F) : Formula language [.num] F :=
  Uniform.guard.substituteFree (VariableSubstitution.weakenBound (σ:=language) Kind.num σ)

private theorem hereditary (σ : Actual inputScope F) (n : Num F) :
    (restriction σ).instantiateTop n = RawAccessibleNames.guard (nu n) := by
  let a : Actual [.num] F := VariableSubstitution.cons n VariableSubstitution.empty
  exact subst_guard (nu (.fvar (.here : Variable [Kind.num] Kind.num))) a

private theorem read {b : Uniform.Table} (h : formulaRank b ≤ 28)
    (σ : Actual inputScope F) (n L : Num F)
    (guard : Deduction Γ (RawAccessibleNames.guard (nu n)) k d)
    (cert : Deduction Γ (plug b (args L n (σ .here))) k d) :
    Deduction Γ ((Uniform.accepted b).substituteFree σ) (max k 32) (d+3) := by
  rw [← actual b σ n L] at cert
  rw [← hereditary σ n] at guard
  have value := Deduction.exIBound (atOutput (requested b σ) n) L cert
  have body := guard.andI value
  let q := (restriction σ).conj (.existsE .num (requested b σ))
  have out := Deduction.exIBound q n body
  have eq : (Uniform.accepted b).substituteFree σ = .existsE .num q := by
    simp only [Uniform.accepted,result,Formula.substituteFree,Substitution.free_map,
      Formula.substitute,Formula.substituteMapped,VariableSubstitution.liftBound_boundId,
      q,restriction,requested]
  rw [eq]
  apply out.enlarge
  · have rg : formulaRank (restriction σ) = 11 := rfl
    have rs : sortRank Kind.num = 0 := rfl
    simp only [q,formulaRank,rank_instantiate,rank_atOutput,rg,rs,price,Nat.zero_max]
    omega
  · omega

/-- No bound on the rank, depth or length of the later context is needed.
The two terms are chosen in that context, after the input substitution. -/
theorem direct (σ : Actual inputScope F) (n L : Num F)
    (guard : Deduction Γ (RawAccessibleNames.guard (nu n)) k d)
    (cert : Deduction Γ (plug (Uniform.table MatrixEval.check) (args L n (σ .here))) k d) :
    Deduction Γ (Critical.conclusion.substituteFree σ) (max k 32) (d+3) :=
  read Uniform.check_rank σ n L guard cert

end Q5Bounds.Frontend.Source.Forcing.Realize.Critical.CodeReadout
