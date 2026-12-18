import Q5Bounds.Frontend.Classes

/-!
# Replacement from Collection and Separation

All instances are formulas of the raw language, with arbitrary parameters.
The set existence principles are proof inputs. Membership is literal raw
membership, so the uniqueness clause uses equality at the raw sort.

The first two free slots of R stand for the output y and the input x.
Given the indicated instances, `replacement` proves
`(∀ x ∈ a, ∃! y, R(y,x)) → ∃ b, ∀ y, y ∈ b ↔ ∃ x ∈ a, R(y,x)`.
-/

namespace Q5Bounds.Frontend.Sets
open LaverWA0 YesMetaZFC.Logic YesMetaZFC.Logic.FirstOrder
open CutoffCompactness ScopeCalculus

variable {F G : Ctx} {Γ : Assumptions F}

private abbrev v : Raw (.raw :: F) := .fvar .here
private abbrev w : Raw (.raw :: .raw :: F) := .fvar (.there .here)
private abbrev u : Raw (.raw :: .raw :: .raw :: F) := .fvar (.there (.there .here))

private theorem rename_exists (ρ : VariableRenaming F G) (P : Form (.raw :: F)) :
    (P.existsFreeTop Kind.raw).renameFree ρ =
      (P.renameFree (VariableRenaming.lift ρ)).existsFreeTop Kind.raw := by
  change Formula.existsE Kind.raw
    (P.abstractFreeTop.renameMapped (VariableRenaming.lift VariableRenaming.id) ρ) = _
  rw [VariableRenaming.lift_id]
  simp only [Formula.existsFreeTop, Formula.abstractFreeTop, Formula.renameFree, Renaming.free,
    Formula.rename, Substitution.abstractFreeTop, Formula.substitute]
  rw [← Formula.substituteMapped_of_renaming ρ,
      ← Formula.substituteMapped_of_renaming _ P,
      Formula.substituteMapped_comp, Formula.substituteMapped_comp]
  congr 2
  funext _ i
  cases i <;> rfl

/-- The newest parameter is a set with exactly the members satisfying P. -/
def represents (P : Form (.raw :: F)) : Form (.raw :: F) :=
  ((member v w).iff (underParam .raw P)).forallFreeTop Kind.raw

/-- The predicate has a set of exactly its solutions. -/
def isSet (P : Form (.raw :: F)) : Form F :=
  (represents P).existsFreeTop Kind.raw

/-- Every object satisfying P belongs to the newest parameter. -/
def bounds (P : Form (.raw :: F)) : Form (.raw :: F) :=
  ((underParam .raw P).imp (member v w)).forallFreeTop Kind.raw

/-- For each c there is a set of all members of c satisfying P. -/
def separation (P : Form (.raw :: F)) : Form F :=
  (isSet ((member v w).conj (underParam .raw P))).forallFreeTop Kind.raw

private theorem isSet_weaken (P : Form (.raw :: F)) :
    (isSet P).weakenFree Kind.raw = isSet (underParam .raw P) := by
  change (isSet P).renameFree (VariableRenaming.weaken Kind.raw) = _
  unfold isSet represents
  rw [rename_exists, rename_forall]
  change Formula.existsFreeTop (σ := language) Kind.raw
    (((member v w).iff ((underParam .raw P).renameFree
      (VariableRenaming.lift (VariableRenaming.lift (VariableRenaming.weaken Kind.raw))))).forallFreeTop Kind.raw) = _
  simp only [underParam, Formula.renameFree, Renaming.free, Formula.rename, Formula.renameMapped_comp]
  congr 5
  funext _ i
  cases i <;> rfl

/-- If P has a bounding set, Separation cuts that set down to exactly P. -/
def boundedSeparation (P : Form (.raw :: F))
    (bound : Proof Γ ((bounds P).existsFreeTop Kind.raw))
    (sep : Proof Γ (separation P)) : Proof Γ (isSet P) := by
  refine .exE (p := bounds P) bound ?_
  rw [isSet_weaken]
  let Q := underParam .raw P
  let D := (member v w).conj Q
  let h := (Proof.allEHere (p := isSet D) (sep.lift Kind.raw)).weaken (bounds P)
  refine .exE (p := represents D) h ?_
  let Δ := represents D :: liftHyps Kind.raw (bounds P :: liftHyps Kind.raw Γ)
  refine .exIHere (p := represents Q) (.allI ?_)
  let law := Proof.allEHere (p := (member v w).iff (underParam .raw D))
    (Δ := liftHyps Kind.raw Δ) (.hyp .here)
  let b : Proof Δ ((bounds P).weakenFree Kind.raw) := .hyp (.there .here)
  unfold bounds at b
  rw [weaken_forall] at b
  let inc := Proof.allEHere (p := (underParam .raw Q).imp (member v u)) (b.lift Kind.raw)
  exact .iffI (.intro (((law.forward.weaken _).mp (.hyp .here)).right))
    (.intro ((law.backward.weaken _).mp (.andI ((inc.weaken _).mp (.hyp .here)) (.hyp .here))))

/-- The output in the newest slot is the unique solution for this input. -/
def unique (R : Form (.raw :: F)) : Form (.raw :: F) :=
  R.conj (((underParam .raw R).imp (.equal w v)).forallFreeTop Kind.raw)

private def domain (a : Raw F) : Form (.raw :: F) :=
  member v (a.weakenFree Kind.raw)

private def extend (R : Form (.raw :: .raw :: F)) : Form (.raw :: .raw :: .raw :: F) :=
  R.renameFree (VariableRenaming.lift (VariableRenaming.lift (VariableRenaming.weaken Kind.raw)))

/-- Each x in a has some output y with R(y,x). -/
def total (a : Raw F) (R : Form (.raw :: .raw :: F)) : Form F :=
  ((domain a).imp (R.existsFreeTop Kind.raw)).forallFreeTop Kind.raw

/-- A set c covers the relation on a when every input in a has a witness in c. -/
def covers (a : Raw F) (R : Form (.raw :: .raw :: F)) : Form (.raw :: F) :=
  ((underParam .raw (domain a)).imp
    (((member v u).conj (extend R)).existsFreeTop Kind.raw)).forallFreeTop Kind.raw

/-- If R is total on a, some set covers R on a. -/
def collection (a : Raw F) (R : Form (.raw :: .raw :: F)) : Form F :=
  (total a R).imp ((covers a R).existsFreeTop Kind.raw)

private def swap : VariableRenaming (.raw :: .raw :: F) (.raw :: .raw :: F) :=
  fun i => match i with
    | .here => .there .here
    | .there j => match j with
      | .here => .here
      | .there k => .there (.there k)

/-- In context y, the predicate ∃ x ∈ a, R(y,x). -/
def image (a : Raw F) (R : Form (.raw :: .raw :: F)) : Form (.raw :: F) :=
  ((((domain a).weakenFree Kind.raw).conj R).renameFree swap).existsFreeTop Kind.raw

private theorem extend_unique (R : Form (.raw :: .raw :: F)) :
    extend (unique R) = unique (extend R) := by
  let ρ : VariableRenaming (.raw :: .raw :: F) (.raw :: .raw :: .raw :: F) :=
    VariableRenaming.lift (VariableRenaming.lift (VariableRenaming.weaken Kind.raw))
  change (extend R).conj
    ((((underParam .raw R).imp (.equal w v)).forallFreeTop Kind.raw).renameFree ρ) = _
  rw [rename_forall]
  change (extend R).conj
    ((((underParam .raw R).renameFree (VariableRenaming.lift ρ)).imp (.equal w v)).forallFreeTop Kind.raw) = _
  unfold unique extend
  simp only [ρ, underParam, Formula.renameFree, Renaming.free, Formula.rename, Formula.renameMapped_comp]
  congr 5
  funext _ i
  cases i <;> rfl

private theorem image_extend (a : Raw F) (R : Form (.raw :: .raw :: F)) :
    underParam .raw (image a R) =
      ((((underParam .raw (domain a)).weakenFree Kind.raw).conj (extend R)).renameFree swap).existsFreeTop Kind.raw := by
  unfold underParam image
  rw [rename_exists]
  simp only [extend, Formula.weakenFree, Formula.renameFree, Renaming.weakenFree,
    Renaming.free, Formula.rename, Formula.renameMapped, Formula.renameMapped_comp]
  congr 4
  · funext _ i
    cases i <;> rfl
  · funext _ i
    cases i with
    | here => rfl
    | there j => cases j <;> rfl

/-- Interchange two fresh raw variables, leaving every old assumption fixed. -/
private def exchange {P : Form (.raw :: .raw :: F)}
    (h : Proof (liftHyps Kind.raw (liftHyps Kind.raw Γ)) P) :
    Proof (liftHyps Kind.raw (liftHyps Kind.raw Γ)) (P.renameFree swap) := by
  let σ : Actual (.raw :: .raw :: F) (.raw :: .raw :: F) := VariableSubstitution.of_renaming swap
  have e (p : Form (.raw :: .raw :: F)) : p.substituteFree σ = p.renameFree swap :=
    Formula.substituteMapped_of_renaming swap p
  have fixed (p : Form F) : ((p.weakenFree Kind.raw).weakenFree Kind.raw).substituteFree σ =
      (p.weakenFree Kind.raw).weakenFree Kind.raw := by
    rw [e]
    simp only [Formula.weakenFree, Formula.renameFree, Renaming.weakenFree, Renaming.free,
      Formula.rename, Formula.renameMapped_comp]
    rfl
  have k := Proof.subst σ h
  unfold liftHyps at k ⊢
  simp only [List.map_map, Function.comp_def, fixed] at k ⊢
  rw [e] at k
  exact k

/-- At a fixed input, the collected witness z belongs to c. For any other
output y, uniqueness gives z = y, so equality substitution gives y ∈ c. -/
private def uniqueBound {Δ : Assumptions (.raw :: .raw :: F)}
    (R : Form (.raw :: .raw :: .raw :: F))
    (h : Proof Δ (((member v u).conj (unique R)).existsFreeTop Kind.raw)) :
    Proof Δ ((R.imp (member v u)).forallFreeTop Kind.raw) := by
  let H := (member v u).conj (unique R)
  refine .exE (p := H) h ?_
  rw [weaken_forall]
  let witness : Proof (H :: liftHyps Kind.raw Δ) H := .hyp .here
  let uniq := Proof.allEHere (p := (underParam .raw R).imp (.equal w v))
    (witness.right.right.lift Kind.raw)
  refine .allI (.intro ?_)
  let eq := (uniq.weaken (underParam .raw R)).mp (.hyp .here)
  exact eq.eqSubst (member v (.fvar (.there (.there (.there (.there .here))))))
    ((witness.left.lift Kind.raw).weaken _)

/-- If the newest parameter contains a unique solution for each input,
it contains every element of the image. -/
def coverBoundsImage {Δ : Assumptions (.raw :: F)}
    (a : Raw F) (R : Form (.raw :: .raw :: F))
    (h : Proof Δ (covers a (unique R))) : Proof Δ (bounds (image a R)) := by
  let A := underParam .raw (domain a)
  let B := extend R
  let Q := (A.weakenFree Kind.raw).conj B
  unfold covers at h
  rw [extend_unique] at h
  let pick := Proof.allEHere (p := A.imp (((member v u).conj (unique B)).existsFreeTop Kind.raw))
    (h.lift Kind.raw)
  let contain := Proof.intro (p := A) (uniqueBound B ((pick.weaken A).mp (.hyp .here)))
  have pointwise : Proof (liftHyps Kind.raw (liftHyps Kind.raw Δ)) (Q.imp (member v u)) := by
    let graph : Proof (Q :: liftHyps Kind.raw (liftHyps Kind.raw Δ)) Q := .hyp .here
    let bound := ((contain.lift Kind.raw).weaken Q).mp graph.left
    exact .intro ((Proof.allEHere (p := B.imp (member v u)) bound).mp graph.right)
  unfold bounds
  rw [image_extend]
  let E : Form (.raw :: .raw :: F) := (Q.renameFree swap).existsFreeTop Kind.raw
  refine .allI (.intro (.exE (p := Q.renameFree swap) (.hyp .here) ?_))
  exact .mp (((exchange pointwise).weaken (E.weakenFree Kind.raw)).weaken _) (.hyp .here)

/-- Functional Replacement on the set a. The instance of Collection is
taken for the predicate saying that y is the unique output for x. Only
Separation for the image predicate is needed. -/
def replacement (a : Raw F) (R : Form (.raw :: .raw :: F))
    (collect : Proof Γ (collection a (unique R)))
    (sep : Proof Γ (separation (image a R))) :
    Proof Γ ((total a (unique R)).imp (isSet (image a R))) := by
  let T := total a (unique R)
  let cover := (collect.weaken T).mp (.hyp .here)
  refine .intro (boundedSeparation (image a R) ?_ (sep.weaken T))
  refine .exE (p := covers a (unique R)) cover ?_
  exact .exIHere (coverBoundsImage a R (.hyp .here))

/-- Discharge the two instances and universally bind all parameters to
obtain a sentence with a proof in the empty context. -/
def replacementSchema (a : Raw F) (R : Form (.raw :: .raw :: F)) :
    Proof [] (Metatheory.Formula.forall_close
      ((collection a (unique R)).imp ((separation (image a R)).imp
        ((total a (unique R)).imp (isSet (image a R)))))) :=
  .closeAll (.intro (.intro (replacement a R (.hyp (.there .here)) (.hyp .here))))

end Q5Bounds.Frontend.Sets
