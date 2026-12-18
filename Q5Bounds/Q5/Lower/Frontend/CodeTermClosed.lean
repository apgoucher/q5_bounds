import Q5Bounds.Q5.Lower.Frontend.CodeTermOutput

/-! # Two closed universal laws yield calibration -/
noncomputable section
namespace Q5Bounds.Frontend.SetProof.GroundMatrix.Terms
open Q5Bounds.Q5.Lower
open LaverWA0 YesMetaZFC.Logic FirstOrder
open CutoffCompactness ScopeCalculus MoveLive
open Source (Deduction)
open CodeInduction CodeInduction.ForcedFinish
open Source.Forcing.Realize.Critical
open RawAccessibleNames (guard)
open RawEventualHeredity (nameEquality)
open RawMemberRepresentative (quotientMember)
open Item1SchemaChallenge (sig)
open Item1IntrinsicQuantified (N)
open Root (Num zero succ plus times)
open MatrixEval (Arg)
open SetArithmetic (Slots two three)
open GraphKit (depth depth_ex depth_and depth_rename)
open VonNeumannArithmetic (ex andF)
open Translation
open Line.Ground (old)
open Link.Accept.Rep (erank qrank)
open Q5Bounds.Frontend.Proof hiding budget
open private LaverWA0.SetArithmetic.Slots.up from Q5Bounds.Theory.Arithmetic
open private Line.Ground.readAll from Q5Bounds.Q5.Lower.Frontend.CodeForceImpIntro
open private Line.Gen.wk Line.Gen.wkTerm Line.Gen.wkGuard from Q5Bounds.Q5.Lower.Frontend.CodeLineGen
variable {F : Ctx} {Γ : Assumptions F} {d e n : Nat} {B : SortContext sig}
variable {s : Slots B [] n} {w : Fin n → Raw F} {σ : Sub B F}
variable {a b : Arg B} {x y u v : Raw F}

open private Reflection.erase from Q5Bounds.Q5.Lower.Frontend.CodeGroundReflection
variable {op : Guards.Op} {J : Ctx}

def body3 (op : Guards.Op) (r t c : Num F) : Form F :=
  let g := graph3 op r t (nu c)
  let e := Formula.equal c (op.eval r t)
  (guard (nu r)).imp ((guard (nu t)).imp ((guard (nu c)).imp ((g.imp e).conj (e.imp g))))

def body2 (op : Guards.Op) (r t : Num F) : Form F :=
  (body3 op (r.weakenFree Kind.num) (t.weakenFree Kind.num) (number .here)).forallFreeTop Kind.num

def body1 (op : Guards.Op) (r : Num F) : Form F :=
  (body2 op (r.weakenFree Kind.num) (number .here)).forallFreeTop Kind.num

def statement (op : Guards.Op) (F : Ctx) : Form F :=
  (body1 op (number (F:=Kind.num :: F) .here)).forallFreeTop Kind.num

/-- One proof of a closed universal law, in the original verifier context. -/
def Closed (op : Guards.Op) : Prop :=
  Deduction start (statement op base) budget budget

private theorem mapped {s : Kind} (x : Expr F s) (τ : Actual F J) :
    (x.weakenFree Kind.num).substituteMapped VariableSubstitution.boundId
      (VariableSubstitution.liftFree Kind.num τ) =
    (x.substituteMapped VariableSubstitution.boundId τ).weakenFree Kind.num := by
  induction x using Term.rec
    (motive_2 := fun k (a : Arguments language [] F k) =>
      (a.weakenFree Kind.num).substituteMapped VariableSubstitution.boundId
        (VariableSubstitution.liftFree Kind.num τ) =
      (a.substituteMapped VariableSubstitution.boundId τ).weakenFree Kind.num) with
  | bvar i => cases i
  | fvar => rfl
  | app f a ih => exact congrArg (Term.app f) ih
  | nil => rfl
  | cons x a ih jh => exact congrArg₂ Arguments.cons ih jh

private theorem substGraph (op : Guards.Op) (r t c : Num F) (τ : Actual F J) :
    inst (graph3 op r t (nu c)) τ = graph3 op
      (r.substituteMapped VariableSubstitution.boundId τ)
      (t.substituteMapped VariableSubstitution.boundId τ)
      (nu (c.substituteMapped VariableSubstitution.boundId τ)) := by
  unfold graph3
  rw [Line.read_ambient,Line.read_ambient,Local.substAmbient]
  apply congrArg (GraphKit.ambient _)
  funext i
  refine Fin.cases rfl (fun j => ?_) i
  exact Fin.cases rfl (fun _ => rfl) j

theorem substBody3 (op : Guards.Op) (r t c : Num F) (τ : Actual F J) :
    inst (body3 op r t c) τ = body3 op
      (r.substituteMapped VariableSubstitution.boundId τ)
      (t.substituteMapped VariableSubstitution.boundId τ)
      (c.substituteMapped VariableSubstitution.boundId τ) := by
  refine congrArg₂ Formula.imp (subst_guard (nu r) τ)
    (congrArg₂ Formula.imp (subst_guard (nu t) τ)
      (congrArg₂ Formula.imp (subst_guard (nu c) τ) ?_))
  have g := substGraph op r t c τ
  refine congrArg₂ Formula.conj (congrArg₂ Formula.imp g ?_)
    (congrArg₂ Formula.imp ?_ g)
  all_goals cases op <;> rfl

theorem substBody2 (op : Guards.Op) (r t : Num F) (τ : Actual F J) :
    inst (body2 op r t) τ = body2 op
      (r.substituteMapped VariableSubstitution.boundId τ)
      (t.substituteMapped VariableSubstitution.boundId τ) := by
  unfold body2
  rw [Reflection.substAll,substBody3,mapped,mapped]
  rfl

theorem substBody1 (op : Guards.Op) (r : Num F) (τ : Actual F J) :
    inst (body1 op r) τ = body1 op (r.substituteMapped VariableSubstitution.boundId τ) := by
  unfold body1
  rw [Reflection.substAll,substBody2,mapped]
  rfl

theorem substStatement (op : Guards.Op) (τ : Actual F J) :
    inst (statement op F) τ = statement op J := by
  unfold statement
  rw [Reflection.substAll,substBody1]
  rfl

theorem carried (law : Closed op) (h : Extension Γ d) :
    Deduction Γ (statement op F) budget d := by
  induction h with
  | initial => exact law
  | lift _ i ih =>
    have t := ih.lift i
    rw [Line.Gen.wk,substStatement] at t
    exact t
  | weaken _ p ih => exact ih.weaken p
  | raise _ u ih => exact ih.enlarge le_rfl u

theorem graphRank (op : Guards.Op) (r t : Num F) (u : Raw F) :
    formulaRank (graph3 op r t u) ≤ 900 := by
  have l := graphDepth op
  unfold graph3
  have g := Line.read_rank (symbol op) (three (nu r) (nu t) u)
  omega

theorem bodyRank3 (op : Guards.Op) (r t c : Num F) :
    formulaRank (body3 op r t c) ≤ 1024 := by
  have g := graphRank op r t (nu c)
  simp only [body3,formulaRank,rank_guard]
  omega

theorem bodyRank2 (op : Guards.Op) (r t : Num F) : formulaRank (body2 op r t) ≤ 1100 := by
  rw [body2,formulaRank_all]
  have a := bodyRank3 op (r.weakenFree Kind.num) (t.weakenFree Kind.num) (number .here)
  change formulaRank _ + 2 ≤ 1100
  omega

theorem bodyRank1 (op : Guards.Op) (r : Num F) : formulaRank (body1 op r) ≤ 1200 := by
  rw [body1,formulaRank_all]
  have a := bodyRank2 op (r.weakenFree Kind.num) (number .here)
  change formulaRank _ + 2 ≤ 1200
  omega

theorem statementRank (op : Guards.Op) (F : Ctx) : formulaRank (statement op F) ≤ 2048 := by
  rw [statement,formulaRank_all]
  have a := bodyRank1 op (number (F:=.num::F) .here)
  change formulaRank _ + 2 ≤ 2048
  omega

theorem instantiate (law : Closed op) (h : Extension Γ d) (r t c : Num F) :
    Deduction Γ (body3 op r t c) budget (d+3) := by
  have lo : 4096 ≤ budget := by decide
  have p := carried law h
  unfold statement at p
  have u : Deduction Γ (body1 op r) budget (d+1) := by
    have eq : inst (body1 op (number (F:=.num::F) .here)) (VariableSubstitution.instantiateFreeTop r) =
        body1 op r := by rw [substBody1]; rfl
    rw [← eq]
    apply (p.allE r).enlarge _ le_rfl
    have a := bodyRank1 op (number (F:=.num::F) .here)
    omega
  unfold body1 at u
  have v : Deduction Γ (body2 op r t) budget (d+2) := by
    have eq : inst (body2 op (r.weakenFree Kind.num) (number .here))
        (VariableSubstitution.instantiateFreeTop t) = body2 op r t := by
      rw [substBody2,Reflection.erase]; rfl
    rw [← eq]
    apply (u.allE t).enlarge _ le_rfl
    have a := bodyRank2 op (r.weakenFree Kind.num) (number .here)
    omega
  unfold body2 at v
  have eq : inst (body3 op (r.weakenFree Kind.num) (t.weakenFree Kind.num) (number .here))
      (VariableSubstitution.instantiateFreeTop c) = body3 op r t c := by
    rw [substBody3,Reflection.erase,Reflection.erase]; rfl
  rw [← eq]
  apply (v.allE c).enlarge _ le_rfl
  have a := bodyRank3 op (r.weakenFree Kind.num) (t.weakenFree Kind.num) (number .here)
  omega

theorem Closed.triples (law : Closed op) : Triples op := by
  intro F Γ d r t c h a b e
  have n := instantiate law h r t c
  unfold body3 at n
  have j := ((n.mp a).mp b).mp e
  have g := graphRank op r t (nu c)
  have lo : 4096 ≤ budget := by decide
  refine ⟨by omega,by rw [formulaRank]; omega,?_,?_⟩
  · apply j.left.enlarge
    · simp only [formulaRank]; omega
    · omega
  · apply j.right.enlarge
    · simp only [formulaRank]; omega
    · omega

theorem fromClosed (add : Closed .add) (mul : Closed .mul) : TermConversion :=
  fromTriples add.triples mul.triples

theorem calibrateClosed (add : Closed .add) (mul : Closed .mul) : Calibration :=
  TermConversion.calibration (fromClosed add mul)

end Q5Bounds.Frontend.SetProof.GroundMatrix.Terms
end
