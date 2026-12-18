import Q5Bounds.Q5.Lower.Frontend.Domain
import Q5Bounds.Q5.Lower.Frontend.CodeLocalLogic

/-! # Matching the transfer clauses with the reflected witness formula -/
namespace Q5Bounds.Frontend.Source.Forcing.Realize.Critical.Local
open Q5Bounds.Q5 Q5Bounds.Q5.Lower GraphKit
open LaverWA0 YesMetaZFC.Logic YesMetaZFC.Logic.FirstOrder
open CutoffCompactness ScopeCalculus MoveLive
open Uniform (inputScope)
open Proof

open RawAccessibleNames (guard)
open RawMemberRepresentative (quotientMember)
open VonNeumannArithmetic (ex andF)
open private Q5Bounds.Frontend.abstractTerm from Q5Bounds.Q5.Lower.Frontend.Reflect
open private Q5Bounds.Q5.Lower.GraphKit.ambient_rank from Q5Bounds.Q5.Lower.GraphExistence

variable {F G : Ctx} {m n : Nat}

abbrev top : Raw (.raw :: F) := .fvar .here
abbrev old (x : Raw F) := x.weakenFree Kind.raw

private theorem substAll (P : Pred G) (σ : Actual G F) :
    inst (P.forallFreeTop Kind.raw) σ = (pullNext P σ).forallFreeTop Kind.raw := by
  simp only [inst,pullNext,Formula.substituteFree,Formula.forallFreeTop,Formula.abstractFreeTop,
    Formula.substitute,Substitution.abstractFreeTop,Substitution.free_map,Formula.substituteMapped]
  rw [Formula.substituteMapped_comp,Formula.substituteMapped_comp]
  congr 2
  funext i v
  cases v with
  | here => rfl
  | there v => exact (Q5Bounds.Frontend.abstractTerm (σ v)).symm

private theorem mapped {s : Kind} (x : Expr G s) (σ : Actual G F) :
    (x.weakenFree Kind.raw).substituteMapped VariableSubstitution.boundId (VariableSubstitution.liftFree Kind.raw σ) =
      (x.substituteMapped VariableSubstitution.boundId σ).weakenFree Kind.raw := by
  induction x using Term.rec (motive_2 := fun k (a : Arguments language [] G k) =>
    (a.weakenFree Kind.raw).substituteMapped VariableSubstitution.boundId
      (VariableSubstitution.liftFree Kind.raw σ) =
    (a.substituteMapped VariableSubstitution.boundId σ).weakenFree Kind.raw) with
  | bvar i => cases i
  | fvar => rfl
  | app f a ih => exact congrArg (Term.app f) ih
  | nil => rfl
  | cons x a ih jh => exact congrArg₂ Arguments.cons ih jh

theorem substAmbient (P : HF.Formula n) (ρ : Fin n → Raw G) (σ : Actual G F) :
    inst (ambient P ρ) σ =
      ambient P (fun i => (ρ i).substituteMapped VariableSubstitution.boundId σ) := by
  induction P generalizing G F with
  | bot => rfl
  | eq => exact subst_nameEquality ..
  | mem => exact subst_quotientMember ..
  | imp P Q ih jh => exact congrArg₂ Formula.imp (ih ρ σ) (jh ρ σ)
  | all P ih =>
    rw [ambient,ambient,substAll]
    apply congrArg (Formula.forallFreeTop (σ := language) Kind.raw)
    let t : Actual (.raw :: G) (.raw :: F) := VariableSubstitution.liftFree Kind.raw σ
    let v : Fin _ → Raw (.raw :: G) := Fin.cases top (fun i => old (ρ i))
    refine congrArg₂ Formula.imp (subst_guard top t) ((ih v t).trans ?_)
    apply congrArg (ambient P)
    funext i
    exact Fin.cases rfl (fun j => mapped (ρ j) σ) i

theorem ambientRename (P : HF.Formula n) (f : Fin n → Fin m) (ρ : Fin m → Raw F) :
    ambient (SetArithmetic.rename f P) ρ = ambient P (ρ ∘ f) := by
  induction P generalizing F m with
  | bot | eq | mem => rfl
  | imp P Q ih jh => exact congrArg₂ Formula.imp (ih ..) (jh ..)
  | all P ih =>
    rw [SetArithmetic.rename,ambient,ambient,ih]
    congr 3
    funext i
    exact Fin.cases rfl (fun _ => rfl) i

variable (P : HF.Formula 2) (x c : Raw inputScope)
abbrev payload := ambient P (SetArithmetic.two (top : Raw (.raw :: inputScope)) (old x))
abbrev boundMem := quotientMember (top : Raw (.raw :: inputScope)) (old c)
abbrev find := inst (ambientPattern (ex P)) (oneArg x)
abbrev inside := inst (ambientPattern (boundedBy P)) (twoArgs c x)
abbrev localize := graphLaw cutoff (counterexample (.imp P .bot)) (oneArg x)

theorem find_eq : find P x = seek (guard top) (payload P x) := by
  erw [find,ambientPattern,substAmbient]
  have e : (fun i : Fin 1 => oneArg x (ScopeTransfer.slot 1 i)) = fun _ => x :=
    funext (Fin.cases rfl fun i => nomatch i)
  change ambient (ex P) (fun i : Fin 1 => oneArg x (ScopeTransfer.slot 1 i)) = _
  rw [e]
  rfl

theorem inside_eq : inside P x c = seek (guard top) (both (boundMem c) (payload P x)) := by
  erw [inside,ambientPattern,substAmbient]
  have eq : (fun i : Fin 2 => twoArgs c x (ScopeTransfer.slot 2 i)) = SetArithmetic.two c x :=
    funext (Fin.cases rfl fun i => Fin.cases rfl (fun j => nomatch j) i)
  change ambient (boundedBy P) (fun i : Fin 2 => twoArgs c x (ScopeTransfer.slot 2 i)) = _
  rw [eq]
  let f : Fin 2 → Fin 3 := Fin.cases 0 (fun i => i.succ.succ)
  let ρ : Fin 3 → Raw (.raw :: inputScope) := Fin.cases top (fun i => old (SetArithmetic.two c x i))
  change seek (guard top) (both (boundMem c) (ambient (SetArithmetic.rename f P) ρ)) = _
  have e : ρ ∘ f = SetArithmetic.two top (old x) :=
    funext (Fin.cases rfl fun i => Fin.cases rfl (fun j => nomatch j) i)
  rw [ambientRename,e]

theorem localize_eq :
    localize P x =
    ((evidence (guard top) (payload P x)).existsFreeTop Kind.raw).imp
      (bounded cutoff (evidence (guard top) (payload P x))) := by
  have step : pullNext (counterexample (.imp P .bot)) (oneArg x) =
      evidence (guard top) (payload P x) := by
    unfold counterexample pullNext
    let t : Actual (.raw :: ScopeTransfer.slots 1) (.raw :: inputScope) :=
      VariableSubstitution.liftFree Kind.raw (oneArg x)
    refine congrArg₂ Formula.conj (subst_guard top t) (congrArg Formula.neg ?_)
    change inst (ambientPattern (.imp P .bot)) t = _
    erw [ambientPattern,substAmbient,ambient,ambient]
    refine congrArg (fun ρ => (ambient P ρ).imp .falsum) ?_
    exact funext (Fin.cases rfl fun i => Fin.cases rfl (fun j => nomatch j) i)
  erw [localize,graphLaw,existence,subst_exists,step]

theorem payloadRank (hp : GraphKit.depth P ≤ 620) : formulaRank (payload P x) ≤ 2498 :=
  (Q5Bounds.Q5.Lower.GraphKit.ambient_rank P _).trans
    (Nat.add_le_add_left (Nat.mul_le_mul_left 4 hp) 18)

theorem memberRank : formulaRank (boundMem c) ≤ 18 :=
  Q5Bounds.Q5.Lower.GraphKit.ambient_rank (.mem 0 1 : HF.Formula 2)
    (SetArithmetic.two (top : Raw (.raw :: inputScope)) (old c))

theorem findRank (hp : GraphKit.depth P ≤ 620) : formulaRank (find P x) ≤ 2520 := by
  have b := payloadRank P x hp
  have g : formulaRank (guard (top : Raw (.raw::inputScope))) ≤ 12 := by decide
  rw [find_eq]
  simp only [formulaRank_all,formulaRank]
  omega

theorem insideRank (hp : GraphKit.depth P ≤ 620) : formulaRank (inside P x c) ≤ 2520 := by
  have b := payloadRank P x hp
  have m := memberRank c
  have g : formulaRank (guard (top : Raw (.raw::inputScope))) ≤ 12 := by decide
  rw [inside_eq]
  simp only [both,formulaRank_all,formulaRank]
  omega

end Q5Bounds.Frontend.Source.Forcing.Realize.Critical.Local
