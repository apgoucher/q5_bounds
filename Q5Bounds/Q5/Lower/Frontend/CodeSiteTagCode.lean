import Q5Bounds.Q5.Lower.Frontend.CodeSiteTagFixedCost
import Q5Bounds.Q5.Lower.Frontend.CodeSiteTagStack

/-! # Literal codes of open pure formulas

The assignment stack represents the de Bruijn variables. The code does
not mention the slot containing that stack. -/
noncomputable section
namespace Q5Bounds.Frontend.SetProof.Prepared.Tag
open Q5Bounds.Q5.Lower
open LaverWA0 VonNeumannArithmetic
open YesMetaZFC.Logic FirstOrder
open MatrixEval.RejectPath (Pattern)
open WholenessProof (lang)
open SetArithmetic (rename)
open Q5Bounds.Choice.Relativize (rel)
open GraphKit (depth depth_rename)
open private LaverWA0.WholenessProof.onTuple LaverWA0.WholenessProof.top
  LaverWA0.WholenessProof.wk from Q5Bounds.Theory.WholenessProof
open private Q5Bounds.Q5.Lower.MatrixEval.RejectRoot.fixed
  from Q5Bounds.Q5.Lower.RejectRoot
variable {n m k : Nat}

def index (i : Fin k) : Pattern := .node (.lit 0) (.lit i.val)

def code : {k : Nat} → HF.Formula k → Pattern
  | _, .bot => .node (.lit 0) (.lit 0)
  | _, .mem i j => .node (.lit 2) (.node (index i) (.node (index j) (.lit 0)))
  | _, .eq i j => .node (.lit 3) (.node (index i) (index j))
  | _, .imp p q => .node (.lit 7) (.node (code p) (code q))
  | _, .all p => .node (.lit 9) (code p)

theorem tupleCode (p : HF.Formula k) {B : SortContext lang}
    (v : Fin k → Term lang B [] ())
    (scope : ∀ i, ∃ j : Variable B (), v i = .bvar j ∧ j.index = i.val) :
    Q5Bounds.Q5.Lower.MatrixEval.RejectRoot.fixed (LaverWA0.WholenessProof.onTuple p v) =
      code p := by
  induction p generalizing B with
  | bot => rfl
  | eq i j =>
    obtain ⟨s,es,a⟩ := scope i
    obtain ⟨t,et,b⟩ := scope j
    rw [LaverWA0.WholenessProof.onTuple,es,et,code,index,index,← a,← b]
    rfl
  | mem i j =>
    obtain ⟨s,es,a⟩ := scope i
    obtain ⟨t,et,b⟩ := scope j
    rw [LaverWA0.WholenessProof.onTuple,es,et,code,index,index,← a,← b]
    rfl
  | imp p q ih jh =>
    rw [LaverWA0.WholenessProof.onTuple,Q5Bounds.Q5.Lower.MatrixEval.RejectRoot.fixed,
      ih v scope,jh v scope,code]
  | all p ih =>
    rw [LaverWA0.WholenessProof.onTuple,Q5Bounds.Q5.Lower.MatrixEval.RejectRoot.fixed,code]
    refine congrArg (Pattern.node (.lit 9)) (ih _ ?_)
    intro i
    refine Fin.cases ⟨.here,rfl,rfl⟩ ?_ i
    intro j
    obtain ⟨s,e,u⟩ := scope j
    refine ⟨.there s,?_,congrArg Nat.succ u⟩
    simp only [Fin.cases_succ,Function.comp_apply,e]
    rfl

theorem patternCode (p : HF.Formula 0) : pattern p = code p :=
  tupleCode p (B:=[]) Fin.elim0 (fun i => i.elim0)

theorem renameRel (p : HF.Formula k) (U : Fin n) (ρ : Fin k → Fin n) (g : Fin n → Fin m) :
    rename g (rel p U ρ) = rel p (g U) (g ∘ ρ) := by
  induction p generalizing m n with
  | bot | eq | mem => rfl
  | imp p q ih jh => rw [rel,rename,ih,jh,rel]
  | all p ih =>
    rw [rel,rename,rename,rename,ih,rel]
    refine congrArg HF.Formula.all (congrArg (HF.Formula.imp _) (congrArg (rel p (g U).succ) ?_))
    funext i
    exact Fin.cases rfl (fun _ => rfl) i

theorem depthRel (p : HF.Formula k) (U : Fin n) (ρ : Fin k → Fin n) (u : Fin m)
    (η : Fin k → Fin m) : depth (rel p U ρ) = depth (rel p u η) := by
  induction p generalizing m n with
  | bot | eq | mem => rfl
  | imp p q ih jh =>
    rw [rel,rel,depth,depth,ih U ρ u η,jh U ρ u η]
  | all p ih =>
    simp only [rel,depth]
    rw [ih U.succ _ u.succ (Fin.cases 0 (Fin.succ ∘ η))]

end Q5Bounds.Frontend.SetProof.Prepared.Tag
end
