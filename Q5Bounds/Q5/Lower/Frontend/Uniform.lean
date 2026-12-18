import Q5Bounds.Q5.Lower.Frontend.BinderCost
import Q5Bounds.Q5.Lower.Frontend.LogicCost
import Q5Bounds.Q5.Lower.UniformVerifier

/-!
# The two outcomes of the fixed verifier

In the rejection branch the proposed output is the input itself, so its
heredity is already available. In the other branch the proof supplies an
output with its own heredity and a finite evaluation table. The search
bound for either certificate is local to that branch.
-/
namespace Q5Bounds.Frontend.Uniform
open Q5Bounds.Q5 Q5Bounds.Q5.Lower
open LaverWA0 YesMetaZFC.Logic YesMetaZFC.Logic.FirstOrder
open CutoffCompactness ScopeCalculus
open GraphSetup (names)
open NumericalEndpoint (translate)

variable {G : Ctx} {Γ : Assumptions G}

private abbrev Test (G : Ctx) := Formula language [.num] G
private abbrev PairTest (G : Ctx) := Formula language [.num,.num] G

/-- Re-introduce the very witness opened by existential elimination. -/
private def keep (b : Test G) {Δ : Assumptions (.num :: G)}
    (h : Proof Δ (b.openBoundTop (σ := language) Kind.num)) :
    Proof Δ ((Formula.existsE (σ := language) Kind.num b).weakenFree (σ := language) Kind.num) := by
  rw [← Formula.existsFreeTop_openBoundTop (σ := language) Kind.num b]
  exact .exIHere h

private def includeLeft (a b : Test G) (h : Proof Γ (.existsE .num a)) :
    Proof Γ (.existsE .num (a.disj b)) :=
  h.exEBound (keep _ (.orL (.hyp .here)))

private def includeRight (a b : Test G) (h : Proof Γ (.existsE .num b)) :
    Proof Γ (.existsE .num (a.disj b)) :=
  h.exEBound (keep _ (.orR (.hyp .here)))

private def openOutput (a : PairTest G) : Test (.num :: G) :=
  a.substituteMapped
    (VariableSubstitution.liftBound (σ := language) Kind.num
      (VariableSubstitution.instantiateTop (FreshVariable.newest (σ := language) Kind.num)))
    (VariableSubstitution.weakenBound (σ := language) Kind.num
      (VariableSubstitution.of_renaming (VariableRenaming.weaken Kind.num)))

private def result (I : Test G) (a : PairTest G) : Form G :=
  .existsE .num (I.conj (.existsE .num a))

/-- Recover both the hereditary output and the table bound, using
each again under the disjunction in the actual verifier. -/
private def accept (I : Test G) (a b : PairTest G) (d : Proof Γ (result I b)) :
    Proof Γ (result I (a.disj b)) := by
  apply Proof.exEBound d
  apply keep
  have pair : Proof (((I.conj (.existsE .num b)).openBoundTop (σ := language) Kind.num) :: liftHyps .num Γ)
      ((I.openBoundTop (σ := language) Kind.num).conj (.existsE .num (openOutput b))) := .hyp .here
  exact .andI pair.left (includeRight (openOutput a) (openOutput b) pair.right)

private def rejectAt (x : Expr G .num) (a : PairTest G) : Form G :=
  (Formula.existsE (σ := language) Kind.num a).instantiateTop x

private def atOutput (a : PairTest G) (x : Expr G .num) : Test G :=
  a.substituteMapped
    (VariableSubstitution.liftBound (σ := language) Kind.num
      (VariableSubstitution.instantiateTop x))
    (VariableSubstitution.weakenBound (σ := language) Kind.num VariableSubstitution.freeId)

/-- Split before choosing an output or a search bound. Only the
non-rejection case needs a reflection argument. -/
private def split (I : Test G) (a b : PairTest G) (x : Expr G .num)
    (input : Proof Γ (I.instantiateTop x))
    (valid : Proof ((rejectAt x a).neg :: Γ) (result I b)) :
    Proof Γ (result I (a.disj b)) := by
  refine .byCases (rejectAt x a) ?_ (accept I a b valid)
  apply Proof.exIBound _ x
  exact .andI (input.weaken _) (includeLeft (atOutput a x) (atOutput b x) (.hyp .here))

/-- The relation before the search bound is quantified. Slots zero,
one and two hold the search bound, proposed answer and input. -/
abbrev Table := Formula language [.num,.num,.num] []

def table (p : MatrixEval.P) : Table :=
  translate (MatrixEval.Limited.compile MatrixEval.Limited.top MatrixEval.registers p)

abbrev inputScope : Ctx := Kind.num :: names
def input : Expr inputScope .num := .fvar .here
def guard : Test inputScope := Clock.guard.renameFree VariableRenaming.empty

private def underSetup (p : Table) : (F : Ctx) → Formula language [.num,.num,.num] F
  | [] => p
  | i :: F => (underSetup p F).renameMapped
      (VariableRenaming.lift (VariableRenaming.lift (VariableRenaming.lift VariableRenaming.id)))
      (VariableRenaming.weaken i)

/-- Open the input while leaving the answer and the search bound as placeholders. -/
def atInput (p : Table) : PairTest inputScope :=
  (underSetup p names).substituteMapped
    (VariableSubstitution.liftBound (σ := language) Kind.num
      (VariableSubstitution.liftBound (σ := language) Kind.num
        (VariableSubstitution.instantiateTop input)))
    (VariableSubstitution.weakenBound (σ := language) Kind.num
      (VariableSubstitution.weakenBound (σ := language) Kind.num
        (VariableSubstitution.of_renaming (VariableRenaming.weaken Kind.num))))

/-- A candidate input with no rejection certificate at the default answer. -/
def noRejection (a : Table) := (rejectAt input (atInput a)).neg

def accepted (b : Table) := result guard (atInput b)

open Proof

private theorem height_keep (b : Test G) {Δ : Assumptions (.num :: G)}
    (h : Proof Δ (b.openBoundTop (σ := language) Kind.num)) :
    (keep b h).height = h.height + 1 := by
  let R := (Formula.existsFreeTop_openBoundTop (σ := language) Kind.num b).symm
  let e := congrArg (Formula.weakenFree (σ := language) Kind.num) R
  unfold keep
  erw [height_mpr e,height_exIHere]

private theorem height_left (a b : Test G) (h : Proof Γ (.existsE .num a)) :
    (includeLeft a b h).height = max h.height 5 + 1 := by
  erw [includeLeft,height_exEBound,height_keep]
  rfl

private theorem height_right (a b : Test G) (h : Proof Γ (.existsE .num b)) :
    (includeRight a b h).height = max h.height 5 + 1 := by
  erw [includeRight,height_exEBound,height_keep]
  rfl

private theorem height_accept (I : Test G) (a b : PairTest G) (d : Proof Γ (result I b)) :
    (accept I a b d).height = max d.height 11 + 1 := by
  unfold accept
  erw [height_exEBound,height_keep,height_andI,height_right]
  rfl

private theorem height_cases (p q : Form G) (l : Proof (p :: Γ) q) (r : Proof (p.neg :: Γ) q) :
    (Proof.byCases p l r).height = max (r.height + 1) (l.height + 2) + 1 := by
  simp only [Proof.byCases,height,Nat.max_zero]

private theorem height_split (I : Test G) (a b : PairTest G) (x : Expr G .num)
    (valid : Proof ((rejectAt x a).neg :: I.instantiateTop x :: Γ) (result I b)) :
    (split I a b x (.hyp .here) valid).height = max valid.height 11 + 3 := by
  unfold split
  erw [height_cases,height_accept,height_exIBound,height_andI,height_left]
  change max (max valid.height 11 + 1 + 1) 10 + 1 = _
  omega

private theorem heightIntro {p q : Form G} (d : Proof (p :: Γ) q) :
    d.intro.height = d.height + 1 := by rw [height]

end Q5Bounds.Frontend.Uniform
