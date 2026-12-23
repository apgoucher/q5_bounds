import Q5Bounds.Q5.Lower.Frontend.CodeUnionAgreement

/-! # Restricting a literal domain by an ambient predicate with four parameters -/
noncomputable section
namespace Q5Bounds.Frontend.SetProof.RawSeparate
open Q5Bounds.Q5.Lower
open LaverWA0 YesMetaZFC.Logic YesMetaZFC.Logic.FirstOrder
open CutoffCompactness ScopeCalculus MoveLive
open Source (Deduction)
open Source.Forcing.Realize.Critical
open CodeInduction CodeInduction.Quot
open RawAccessibleNames (guard)
open Proof
open RawUnion (Idx up lower)
open GraphKit (ambient depth)
open ForcedFinish.Link (quantified both)
open ForcedFinish.Link.Accept.Natural (ambientCost shift)
variable {F : Ctx} {Γ : Assumptions F} {k d : Nat}
  {x y z a b t w : Idx F}

open Uniform (inputScope)
open private Local.outerTheorem from Q5Bounds.Q5.Lower.Frontend.CodeLocalIssue
open private Q5Bounds.Frontend.Sets.rename_exists from Q5Bounds.Frontend.Sets
variable {G : Ctx} {P : HF.Formula 5} {σ : Fin 4 → Idx F}

def select (P : HF.Formula 5) (σ : Fin 4 → Idx F) (a t : Idx F) :=
  (lit t a).conj (atArg P σ t)
def point (P : HF.Formula 5) (σ : Fin 4 → Idx F) (a b t : Idx F) :=
  (lit t b).iff (select P σ a t)
def owner (P : HF.Formula 5) (σ : Fin 4 → Idx F) (a b : Idx F) : Form F :=
  (point P (up ∘ σ) (up a) (up b) .here).forallFreeTop Kind.raw

theorem selectRank (p : depth P ≤ 100) (σ : Fin 4 → Idx F) (a t : Idx F) :
    formulaRank (select P σ a t) ≤ 420 := by
  have h := argRank P σ t p
  have g : formulaRank (lit t a) = 0 := rfl
  simp only [select,formulaRank,g]
  omega

theorem pointRank (p : depth P ≤ 100) (σ : Fin 4 → Idx F) (a b t : Idx F) :
    formulaRank (point P σ a b t) ≤ 430 := by
  have h := selectRank p σ a t
  have g : formulaRank (lit t b) = 0 := rfl
  simp only [point,formulaRank,g]; omega

theorem ownerRank (p : depth P ≤ 100) (σ : Fin 4 → Idx F) (a b : Idx F) :
    formulaRank (owner P σ a b) ≤ 432 := by
  have r := pointRank p (up ∘ σ) (up a) (up b) .here
  rw [owner,formulaRank_all]; omega

theorem renameSelect (P : HF.Formula 5) (σ : Fin 4 → Idx F) (a t : Idx F)
    (ρ : VariableRenaming F G) :
    (select P σ a t).renameFree ρ = select P (fun i => ρ (σ i)) (ρ a) (ρ t) := by
  refine congrArg₂ Formula.conj rfl ?_
  change (atArg P σ t).renameFree ρ = _
  refine Eq.trans (Formula.substituteMapped_of_renaming ρ (atArg P σ t)).symm ?_
  change inst (ambient P (Fin.cases (nm t) (nm ∘ σ))) (VariableSubstitution.of_renaming ρ) = _
  rw [Local.substAmbient]
  exact congrArg (ambient P) (funext (Fin.cases rfl fun _ => rfl))

theorem renameOwner (P : HF.Formula 5) (σ : Fin 4 → Idx F) (a b : Idx F)
    (ρ : VariableRenaming F G) :
    (owner P σ a b).renameFree ρ = owner P (fun i => ρ (σ i)) (ρ a) (ρ b) := by
  rw [owner,rename_forall,owner]
  apply congrArg (Formula.forallFreeTop (σ:=language) Kind.raw)
  exact congrArg₂ Formula.iff rfl (renameSelect (G:=.raw :: G) P (up ∘ σ) (up a) .here
    (VariableRenaming.lift ρ))

abbrev Q : Ctx := .raw :: .raw :: .raw :: .raw :: .raw :: inputScope
abbrev base : Assumptions Q :=
  Quot.Input.add (Quot.Input.add (Quot.Input.add (Quot.Input.add (Quot.Input.add context))))
abbrev src : Idx Q := .here
def env : Fin 4 → Idx Q := Fin.cases (up .here) (Fin.cases (up (up .here))
  (Fin.cases (up (up (up .here))) (Fin.cases (up (up (up (up .here)))) Fin.elim0)))
abbrev classBody (P : HF.Formula 5) := select P (up ∘ env) (up src) .here
abbrev C : Ctx := .cls :: Q
abbrev B : Ctx := .raw :: C
abbrev X : Cls C := .fvar .here
abbrev arg : Idx C := .there src
abbrev inc (z : Idx Q) : Idx C := .there z
abbrev shownAt : Form (.raw :: B) :=
  Q5Bounds.Frontend.belongs top ((X.weakenFree Kind.raw).weakenFree Kind.raw)
abbrev slot : Idx B := .here
abbrev declaredAt : Form (.raw :: B) :=
  (lit .here (up slot)).iff ((lower .here (up slot)).conj shownAt)
abbrev issued : Form B :=
  (lower (up arg) slot).conj (declaredAt.forallFreeTop Kind.raw)
abbrev classified (P : HF.Formula 5) := classLaw (classBody P) :: liftHyps .cls base
abbrev published (P : HF.Formula 5) := issued :: liftHyps .raw (classified P)
abbrev checked (P : HF.Formula 5) := liftHyps .raw (published P)
def keys := up ∘ up ∘ inc ∘ env

private theorem under {u : Form F} (h : Deduction Γ u k d) :
    Deduction (Quot.Input.add Γ) (u.weakenFree Kind.raw) k (d+2) :=
  (h.lift .raw).weaken _

private theorem issue : Deduction (liftHyps .cls base) (issued.existsFreeTop Kind.raw) 5961 145 := by
  have h := (under (under (under (under (under Local.outerTheorem))))).lift .cls
  apply (((h.allEBound (nm arg)).allEBound X).allEBound X).enlarge <;> decide +kernel

private theorem classShift (P : HF.Formula 5) :
    (classLaw (classBody P)).weakenFree Kind.raw =
    (shownAt.iff (select P keys (up (up arg)) .here)).forallFreeTop Kind.raw := by
  rw [classLaw,weaken_forall]
  apply congrArg (Formula.forallFreeTop (σ:=language) Kind.raw)
  refine congrArg₂ Formula.iff rfl ?_
  change ((classBody P).renameFree
    (VariableRenaming.lift (VariableRenaming.weaken Kind.cls))).renameFree
    (VariableRenaming.lift (VariableRenaming.weaken Kind.raw)) = _
  rw [classBody,renameSelect,renameSelect]
  rfl

private theorem classAt (p : depth P ≤ 100) :
    Deduction (checked P) (shownAt.iff (select P keys (up (up arg)) .here)) 5961 4 := by
  have d : Deduction (classified P) (classLaw (classBody P)) 0 0 := .hyp .here
  have a := (d.lift .raw).weaken issued
  rw [classShift] at a
  apply (Local.Owner.opened a).enlarge _ le_rfl
  have c := selectRank p keys (up (up arg)) .here
  have r : formulaRank shownAt ≤ 10 := by decide
  simp only [formulaRank]; omega

private theorem tests (P : HF.Formula 5) : RawUnion.OrderTests (checked P) 123 := by
  have o : RawUnion.OrderTests base 118 :=
    ((((RawUnion.tests.lift.weaken _).lift.weaken _).lift.weaken _).lift.weaken _).lift.weaken _
  have u : RawUnion.OrderTests (liftHyps .cls base) 119 :=
    ⟨o.down.lift .cls,o.trans.lift .cls⟩
  exact ((u.weaken _).lift.weaken _).lift

open private Local.Owner.compare from Q5Bounds.Q5.Lower.Frontend.CodeOwnerLogic

private theorem compare {M B X A P T : Form F}
    (issued : Deduction Γ (M.iff (B.conj X)) 5961 130)
    (cl : Deduction Γ (X.iff (A.conj P)) 5961 130)
    (higher : Deduction Γ T 5961 130)
    (chain : Deduction Γ (A.imp (T.imp B)) 5961 130)
    (m : formulaRank M ≤ 500) (b : formulaRank B ≤ 500)
    (x : formulaRank X ≤ 500) (a : formulaRank A ≤ 500) (p : formulaRank P ≤ 500) :
    Deduction Γ (M.iff (A.conj P)) 5961 142 := by
  obtain ⟨u,ur,uh⟩ := issued
  obtain ⟨v,vr,vh⟩ := cl
  obtain ⟨w,wr,wh⟩ := higher
  obtain ⟨z,zr,zh⟩ := chain
  refine ⟨Local.Owner.compare u v w z,?_,?_⟩
  · have dist (a b c : Nat) : max a b + c = max (a+c) (b+c) := by omega
    simp only [Local.Owner.compare,rank_iffI,rank_andI,rank_forward,rank_backward,rank_left,
      rank_right,Proof.rank,formulaRank,dist,max_le_iff]
    repeat' apply And.intro
    all_goals omega
  · simp only [Local.Owner.compare,height_iffI,height_andI,height_forward,height_backward,
      height_left,height_right,height]
    omega

private theorem checkPoint (p : depth P ≤ 100) :
    Deduction (checked P) (point P keys (up (up arg)) (up slot) .here) 5961 142 := by
  have g : Deduction (published P) issued 0 0 := .hyp .here
  have law : Deduction (checked P) declaredAt 5961 130 := by
    apply (Local.Owner.opened g.right).enlarge <;> decide +kernel
  have above : Deduction (checked P) (lower (up (up arg)) (up slot)) 5961 130 :=
    (g.left.lift .raw).enlarge (of_decide_eq_true rfl) (by decide)
  let a := up (up arg)
  let b := up slot
  have rule : Deduction (checked P) ((lit .here a).imp ((lower a b).imp (lower .here b)))
      5961 130 := by
    have l := ((tests P).down.allEBound (nm a)).allEBound top
    have t := (((tests P).trans.allEBound (nm b)).allEBound (nm a)).allEBound top
    have h : Deduction (lit .here a :: checked P) (lit .here a) 0 0 := .hyp .here
    apply ((t.weaken _).mp ((l.weaken _).mp h)).intro.enlarge <;> decide +kernel
  apply compare (A:=lit .here a) (P:=atArg P keys .here) law
    ((classAt p).enlarge le_rfl (by decide)) above rule
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · exact (argRank _ _ _ p).trans (by decide)

abbrev result (P : HF.Formula 5) := owner P (up ∘ env) (up src) .here
abbrev selected (P : HF.Formula 5) := owner P (up ∘ inc ∘ env) (up arg) slot

private theorem closeRestrictionAt (p : depth P ≤ 100) :
    Deduction (published P) (selected P) 5961 143 := by
  apply (checkPoint p).allI.enlarge _ le_rfl
  exact max_le le_rfl ((Nat.add_le_add_right (pointRank p ..) 2).trans (by decide))

private theorem inClass (p : depth P ≤ 100) :
    Deduction (classified P) (((result P).existsFreeTop Kind.raw : Form Q).weakenFree Kind.cls)
      5961 150 := by
  change Deduction (classified P) (((result P).existsFreeTop Kind.raw : Form Q).renameFree
    (VariableRenaming.weaken Kind.cls)) _ _
  rw [Q5Bounds.Frontend.Sets.rename_exists,result,renameOwner]
  change Deduction (classified P) ((selected P).existsFreeTop Kind.raw) _ _
  obtain ⟨u,ur,uh⟩ := issue.weaken (classLaw (classBody P))
  obtain ⟨w,wr,wh⟩ := closeRestrictionAt p
  refine ⟨u.exE w.exIHere,?_,?_⟩
  · erw [rank_exE,rank_exIHere,formulaRank_ex]
    have h : formulaRank (selected P) ≤ 432 := ownerRank p _ _ _
    have b : formulaRank issued ≤ 100 := by decide
    simp only [sortRank]; omega
  · erw [height_exE,height_exIHere]; omega

theorem restrict (p : depth P ≤ 100) :
    Deduction base ((result P).existsFreeTop Kind.raw) 5961 154 := by
  obtain ⟨w,wr,wh⟩ := inClass p
  refine ⟨Proof.classCase (classBody P) w,?_,?_⟩
  · apply (rank_classCase w).trans
    have d : formulaRank (classBody P) ≤ 420 := selectRank p _ _ _
    have e : formulaRank (result P) ≤ 432 := ownerRank p _ _ _
    have f : Q.length ≤ 20 := by decide
    rw [formulaRank_ex]
    simp only [sortRank]; omega
  · rw [height_classCase]
    have f : Q.length ≤ 20 := by decide
    have g : base.length ≤ 20 := by decide
    omega

open private Quot.moveMem from Q5Bounds.Q5.Lower.Frontend.CodeQuotient
open private ForcedFinish.Link.Convert.get from Q5Bounds.Q5.Lower.Frontend.CodeLinkLogic

theorem pointOut (small : depth P ≤ 100) (o : Deduction Γ (point P σ a b t) 5961 4)
    (m : Deduction Γ (lit t b) 100 1) :
    Deduction Γ (select P σ a t) 5961 6 := by
  have u := selectRank small σ a t
  have l : formulaRank (lit t b) = 0 := rfl
  unfold point at o
  obtain ⟨h,hr,hh⟩ := o
  have f : Deduction Γ ((lit t b).imp (select P σ a t)) 5961 5 := by
    refine ⟨h.forward,?_,?_⟩
    · rw [rank_forward]
      simp only [formulaRank,l]; omega
    · rw [height_forward]; omega
  exact f.mp m

theorem pointIn (small : depth P ≤ 100) (o : Deduction Γ (point P σ a b t) 5961 4)
    (m : Deduction Γ (lit t a) 100 1) (k : Deduction Γ (atArg P σ t) sepK 16275) :
    Deduction Γ (lit t b) sepK 16277 := by
  apply (o.backward.mp (m.andI k)).enlarge _ (by decide)
  have u := argRank P σ t small
  have l : formulaRank (lit t b) = 0 := rfl
  have s : formulaRank (lit t a) = 0 := rfl
  simp only [formulaRank,l,s,select,sepK]; omega

theorem dissect (small : depth P ≤ 100) (o : Deduction Γ (select P σ a t) 5961 6) :
    Deduction Γ (lit t a) 5961 7 ∧ Deduction Γ (atArg P σ t) 5961 7 := by
  have u := argRank P σ t small
  have s : formulaRank (lit t a) = 0 := rfl
  constructor
  · apply o.left.enlarge _ le_rfl
    simp only [formulaRank,s]; omega
  · apply o.right.enlarge _ le_rfl
    simp only [formulaRank,s]; omega

private theorem liveChild (small : F.length ≤ 20) (short : Γ.length ≤ 20)
    (g : Deduction Γ (guard (nm a)) 100 0)
    (m : Deduction Γ (lit t a) 5961 7) : Deduction Γ (guard (nm t)) 5961 66 := by
  have ind := Local.RankStep.hereditaryChildren (F:=F) (Γ:=Γ) small short
  unfold hereditary at ind
  have h : Deduction Γ (((lit .here (up a)).imp (guard top)).forallFreeTop Kind.raw)
      100 64 := by
    apply ((ind.allE (nm a)).mp g).enlarge (of_decide_eq_true rfl) le_rfl
  apply ((h.allE (nm t)).mp m).enlarge <;> exact of_decide_eq_true rfl

abbrev Owners : Ctx := .raw :: Q
abbrev J : Ctx := .raw :: Owners
abbrev T : Ctx := .raw :: J
abbrev scope (P : HF.Formula 5) := result P :: liftHyps .raw base
abbrev container : Idx Owners := .here
abbrev zed : Idx J := .here
abbrev A : Idx J := up (up src)
abbrev H : Idx J := up container
abbrev params := up ∘ up ∘ env
abbrev candidate (P : HF.Formula 5) := guard top :: liftHyps .raw (scope P)
abbrev predAt (P : HF.Formula 5) (z : Idx J) := atArg P params z
abbrev target (P : HF.Formula 5) := both (mem zed A) (predAt P zed)

theorem openResult (p : depth P ≤ 100) :
    Deduction (liftHyps .raw (scope P)) (point P params A H zed) 5961 2 := by
  have d : Deduction (scope P) (result P) 0 0 := .hyp .here
  apply (Local.Owner.opened d).enlarge _ le_rfl
  have c := pointRank p params A H zed
  change max 0 (formulaRank (point P params A H zed)+3) ≤ _
  omega

theorem guardOwner (p : depth P ≤ 100) : Deduction (scope P) (guard top) 5961 80 := by
  let Δ := lit zed H :: liftHyps .raw (scope P)
  have i : Deduction Δ (lit zed H) 100 1 :=
    (Deduction.hyp .here).enlarge (by decide) (by decide)
  have h := pointOut p (((openResult p).weaken _).enlarge le_rfl (by decide)) i
  have g : Deduction Δ (guard (nm A)) 100 0 :=
    (Deduction.hyp (.there (.there .here))).enlarge (by decide) le_rfl
  have live := liveChild (by decide) (of_decide_eq_true rfl) g (dissect p h).1
  have c : Deduction (scope P) (Local.RankStep.guardedChildren Q) 5961 68 := by
    apply live.intro.allI.enlarge <;> decide +kernel
  have r : Deduction (Local.RankStep.guardedChildren Q :: scope P) (guard top) 100 33 :=
    Local.RankStep.guardI ((Deduction.hyp .here).enlarge (by decide) (by decide))
  apply (c.cut r).enlarge <;> decide +kernel

abbrev branch (P : HF.Formula 5) (q : Form J) (b : Idx J) :=
  Quot.pick zed b :: liftHyps .raw (q :: candidate P)
abbrev lifted := up ∘ params

variable {b' : Idx J} {q : Form J}

theorem branchPoint (p : depth P ≤ 100) :
    Deduction (branch P q b') (point P lifted (up A) (up H) .here) 5961 4 := by
  have m : Deduction (candidate P) (owner P params A H) 0 0 := by
    have t : (result P).renameFree (VariableRenaming.weaken Kind.raw) = owner P params A H :=
      renameOwner P (up ∘ env) (up src) .here (VariableRenaming.weaken Kind.raw)
    rw [← t]
    exact .hyp (.there .here)
  have l := (Local.Owner.opened (m.weaken q)).weaken (Quot.pick zed b')
  apply l.enlarge _ le_rfl
  have r := pointRank p lifted (up A) (up H) .here
  change max 0 (formulaRank (point P lifted (up A) (up H) .here) + 3) ≤ _
  omega

private theorem branchLaws (P : HF.Formula 5) (q : Form J) (b' : Idx J) :
    Laws (branch P q b') 14157 := by
  have pushLaws {F : Ctx} {Γ : Assumptions F} {d : Nat} (h : Laws Γ d) :
      Laws (Quot.Input.add Γ) (d+2) := (h.lift .raw).weaken _
  have b : Laws base 14150 := pushLaws (pushLaws (pushLaws (pushLaws (pushLaws startLaws))))
  have g : Laws (scope P) 14152 := (b.lift .raw).weaken _
  have j : Laws (candidate P) 14154 := (g.lift .raw).weaken _
  exact ((j.weaken q).lift .raw).weaken _

theorem branchParams (P : HF.Formula 5) (q : Form J) (b' : Idx J) :
    Live (branch P q b') lifted := by
  refine Fin.cases ?_ (Fin.cases ?_ (Fin.cases ?_ (Fin.cases ?_ (fun i => i.elim0))))
  · exact (Deduction.hyp (.there (.there (.there (.there (.there .here)))))).enlarge
      (by decide) le_rfl
  · exact (Deduction.hyp (.there (.there (.there (.there (.there (.there .here))))))).enlarge
      (by decide) le_rfl
  · exact (Deduction.hyp (.there (.there (.there (.there (.there (.there (.there .here)))))))).enlarge
      (by decide) le_rfl
  · exact (Deduction.hyp (.there (.there (.there (.there (.there (.there (.there (.there .here))))))))).enlarge
      (by decide) le_rfl

abbrev pair (b : Idx J) := (lit .here (up b)).conj (ep (up zed) .here)

theorem picked (P : HF.Formula 5) (q : Form J) (b' : Idx J) :
    Deduction (branch P q b') (lit .here (up b')) 100 1 ∧
    Deduction (branch P q b') (ep (up zed) .here) 100 1 := by
  have h : Ref (branch P q b') (pair b') := .here
  exact ⟨RawUnion.litOfPick h,RawUnion.eqOfPick h⟩

theorem transfer (p : depth P ≤ 100) (q : Form J) (b' : Idx J)
    (t : Deduction (branch P q b') (lit .here (up A)) 5961 7) :
    Deduction (branch P q b') ((atArg P lifted (up zed)).imp (atArg P lifted .here)) sepK 16274 ∧
    Deduction (branch P q b') ((atArg P lifted .here).imp (atArg P lifted (up zed))) sepK 16274 := by
  let Δ := branch P q b'
  have a : Deduction Δ (guard (nm (up A))) 100 0 :=
    (Deduction.hyp (.there (.there (.there (.there .here))))).enlarge (by decide) le_rfl
  have z : Deduction Δ (guard (nm (up zed))) 100 100 :=
    (Deduction.hyp (.there (.there .here))).enlarge (by decide) (by decide)
  have c := liveChild (by decide) (of_decide_eq_true rfl) a t
  exact agreement P p (supply (branchLaws P q b') (by decide) lifted (branchParams P q b') z
    (c.enlarge le_rfl (by decide)) (picked P q b').2)

end Q5Bounds.Frontend.SetProof.RawSeparate
end
