import Q5Bounds.Q5.Lower.Frontend.ForcingHierarchyGuard
import Q5Bounds.Q5.Lower.Frontend.CodeFoundationOrdinary
import Q5Bounds.Q5.Lower.Frontend.CodeUnionClose

noncomputable section

/-! # Equality and the actual induction interface before any forcing fields -/
namespace Q5Bounds.Frontend.SetProof.Hierarchy
open Q5Bounds.Q5 Q5Bounds.Q5.Lower
open LaverWA0 YesMetaZFC.Logic YesMetaZFC.Logic.FirstOrder
open CutoffCompactness ScopeCalculus MoveLive
open Source (Deduction)
open Source.Forcing.Realize.Critical
open CodeInduction CodeInduction.Quot
open RawEventualHeredity (nameEquality)
open ForcedFinish.Link.Accept.Natural (same)
open Line.Ground (inductionF)
open private CodeInduction.Quot.columns CodeInduction.Quot.Input.introAll
  from Q5Bounds.Q5.Lower.Frontend.CodeQuotient

private abbrev a : CodeInduction.Quot.R (.raw :: .raw :: Uniform.inputScope) := .there .here
private abbrev b : CodeInduction.Quot.R (.raw :: .raw :: Uniform.inputScope) := .here
private abbrev inside := same (nm a) (nm b) :: Quot.Input.add (Quot.Input.add context)

private theorem extAt :
    Deduction inside (nameEquality (nm a) (nm b)) 16000 14012 := by
  have p : Compose.Pairs inside 113 :=
    (Quot.Input.pairsAdd (Quot.Input.pairsAdd Quot.Input.pairsAtContext)).weaken _
  have diag := Diagonal.reflexive .here (by decide) (by decide +kernel)
    ((Compose.liftPairs .raw p).enlarge le_rfl (by decide))
  obtain ⟨l,r⟩ := CodeInduction.Quot.columns (Γ:=inside) (x:=a) (y:=b)
    (by decide) (by decide +kernel)
    ((Deduction.hyp (.there (.there .here))).enlarge (show 0 ≤ 16000 by decide) le_rfl)
    ((Deduction.hyp (.there .here)).enlarge (show 0 ≤ 16000 by decide) le_rfl)
    diag ((Deduction.hyp .here).enlarge (show 0 ≤ 16000 by decide) le_rfl)
  have j := Merge.byColumns a b (p.enlarge le_rfl (by decide)) (by decide) (by decide +kernel)
  rw [Move.eqAt]
  exact ((j.mp l).mp r).enlarge (by decide) (by decide)

theorem extensionality :
    Deduction context (GraphKit.ambient (PureZFCore.sentence .extensionality) Fin.elim0)
      16000 14017 := by
  have d := CodeInduction.Quot.Input.introAll (CodeInduction.Quot.Input.introAll extAt.intro)
  exact d.enlarge (by decide +kernel) le_rfl

theorem laws : GroundMatrix.Equality.Laws context 16000 14140 := by
  refine ⟨le_rfl,?_,?_,?_,?_,?_⟩
  all_goals rw [Line.read_ambient]
  · exact RawSeparate.startLaws _ (.head _)
  · exact RawSeparate.startLaws _ (.tail _ (.head _))
  · exact RawSeparate.startLaws _ (.tail _ (.tail _ (.head _)))
  · exact RawSeparate.startLaws _ (.tail _ (.tail _ (.tail _ (.head _))))
  · exact extensionality.enlarge le_rfl (by decide)

theorem inductionGround (φ : HF.Formula 1) (small : GraphKit.depth φ ≤ 2^251) :
    Deduction context (GraphKit.ambient (inductionF φ) Fin.elim0)
      (2^255) (2^253 + 4636) := by
  have t := Foundation.RawInduction.openInduction (φ:=φ) small
    (laws.enlarge le_rfl (by decide)) (by decide) (by decide +kernel) Fin.elim0
  rw [Line.read_ambient] at t
  have e : Foundation.RawInduction.vec (Fin.elim0 : Fin 0 → CodeInduction.Quot.R Uniform.inputScope) =
      Fin.elim0 := funext fun i => i.elim0
  rw [e] at t
  exact t

/-! ## Filtered Collection for child graphs and their contributions -/

open VonNeumannArithmetic (ex andF orF entry number)
open SetArithmetic (two rename)
open GraphKit (depth ambient computation)

/-- Each child contributes a set of objects to the recursive value.
For a check name, each child contributes one ordered pair with an empty tag. -/
inductive Operation where
  | rank
  | level
  | check

def relation : Operation → HF.Formula 2
  | .rank => orF (.mem 0 1) (.eq 0 1)
  | .level => .all (.imp (.mem 0 1) (.mem 0 2))
  | .check => ex (andF (VonNeumannArithmetic.empty 0) (VonNeumannArithmetic.ordered 2 0 1))

theorem rankSyntax : computation (relation .rank) = GraphKit.rankFormula := rfl
theorem levelSyntax : computation (relation .level) = GraphKit.levelFormula := rfl

def collectF (p : HF.Formula 2) : HF.Formula 0 :=
  let q : HF.Formula 6 := rename (two 0 1) p
  Atoms.Equation.closeFour (RawCollect.sentenceAt 0 q)

/-- The filter in slots z,x asks for some y in x justifying z. -/
def filterBody (p : HF.Formula 2) : HF.Formula 2 :=
  ex (andF (.mem 0 2) (rename (two 1 0) p))

def bounded (p : HF.Formula 2) : Prop :=
  Deduction context (ambient (collectF p) Fin.elim0) (2^256) 16301 ∧
  Deduction context (ambient (PathSeparate.sepF (filterBody p)) Fin.elim0) 32768 27123

theorem give {p : HF.Formula 2} (h : depth p ≤ 52) : bounded p := by
  constructor
  · exact RawCollect.atFour (P:=rename (two 0 1) p) (by rw [GraphKit.depth_rename]; omega)
  · apply PathSeparate.sepGround _ (by decide)
    simp only [filterBody,GraphKit.depth_ex,GraphKit.depth_and,GraphKit.depth_rename,depth]
    omega

def hereditaryIn : HF.Formula 2 :=
  andF (.mem 0 1) (.all (.imp (.mem 0 1) (.mem 0 2)))

theorem numeralFilters :
    Deduction context (ambient (PathSeparate.sepF (number (0 : Fin 1))) Fin.elim0)
      32768 27123 ∧
    Deduction context (ambient (PathSeparate.sepF hereditaryIn) Fin.elim0) 32768 27123 :=
  ⟨PathSeparate.sepGround _ (by decide) (by decide +kernel),
   PathSeparate.sepGround _ (by decide) (by decide +kernel)⟩

end Q5Bounds.Frontend.SetProof.Hierarchy
end
