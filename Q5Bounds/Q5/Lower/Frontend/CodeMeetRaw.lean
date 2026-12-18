import Q5Bounds.Q5.Lower.Frontend.CodeRankIssue
import Q5Bounds.Q5.Lower.Frontend.CodeInputCongruence
import Q5Bounds.Q5.Lower.Frontend.CodeComposeBase

/-! # Binary intersection of two hereditary names

The declared class uses literal membership in the first set
and quotient membership in the second. -/
noncomputable section
namespace Q5Bounds.Frontend.SetProof.RawMeet
open Q5Bounds.Q5.Lower
open LaverWA0 YesMetaZFC.Logic YesMetaZFC.Logic.FirstOrder
open CutoffCompactness ScopeCalculus MoveLive
open Source (Deduction)
open Source.Forcing.Realize.Critical
open CodeInduction CodeInduction.Quot
open RawAccessibleNames (guard)
open Proof
variable {F : Ctx} {Γ : Assumptions F} {k d : Nat}

open GraphKit (Test standard)
open CodeInduction.Quot.Input (add)
open Local (Pred)
open Local.RankStep (B)
open private Local.outerTheorem from Q5Bounds.Q5.Lower.Frontend.CodeLocalIssue
open private GraphKit.transitivity GraphKit.containment from Q5Bounds.Q5.Lower.GraphFacts
open private Q5Bounds.Frontend.Sets.rename_exists from Q5Bounds.Frontend.Sets

abbrev I (F : Ctx) := Variable F Kind.raw
abbrev up (x : I F) : I (.raw :: F) := .there x
abbrev mark (t a : I F) := below (nm t) (nm a)
abbrev keep (t a b : I F) := (lit t a).conj (mem t b)
abbrev point (t a b c : I F) : Form F := (lit t c).iff (keep t a b)
abbrev law (a b c : I F) : Form F :=
  Formula.forallFreeTop Kind.raw (point .here (up a) (up b) (up c))

abbrev base := add (add context)
abbrev D : Ctx := .cls :: B
abbrev T : Ctx := .raw :: D
abbrev X : Cls D := .fvar .here
abbrev a : I D := .there (.there .here)
abbrev b : I D := .there .here
abbrev entry : Pred T := Q5Bounds.Frontend.belongs top
  ((X.weakenFree Kind.raw).weakenFree Kind.raw)
abbrev issued : Form T := (mark (up a) .here).conj
  (((lit .here (up .here)).iff ((mark .here (up .here)).conj entry)).forallFreeTop Kind.raw)
abbrev test : Pred B := keep .here (up (up .here)) (up .here)
abbrev classified := classLaw test :: liftHyps .cls base
abbrev opened := issued :: liftHyps .raw classified
abbrev check := liftHyps .raw opened
abbrev claim := law (up (up .here) : I (.raw :: B)) (up .here) .here

private theorem issue : Deduction classified (issued.existsFreeTop Kind.raw) 5961 140 := by
  have d := (((((Local.outerTheorem.lift .raw).weaken (guard top)).lift .raw).weaken
    (guard top)).lift .cls)
  apply ((((d.allEBound (nm a)).allEBound X).allEBound X).weaken (classLaw test)).enlarge
    <;> decide +kernel

private theorem marked : Deduction check ((lit .here (up (up a))).imp
    ((mark (up (up a)) (up .here)).imp (mark .here (up .here)))) 5961 124 := by
  have h : Test.deduction GraphKit.containment ∈ standard requests :=
    List.mem_append_left _ (.tail _ (.head _))
  have h' : Test.deduction GraphKit.transitivity ∈ standard requests :=
    List.mem_append_left _ (.tail _ (.tail _ (.head _)))
  have place {u} (e : Deduction context u 5961 108) :=
    (((((((((e.lift .raw).weaken (guard top)).lift .raw).weaken (guard top)).lift .cls).weaken
      (classLaw test)).lift .raw).weaken issued).lift .raw)
  have l := place (Source.Forcing.Realize.Critical.test h)
  have r := place (Source.Forcing.Realize.Critical.test h')
  have x := (l.allEBound (nm (up (up a)))).allEBound top
  have y := ((r.allEBound (nm (up .here))).allEBound (nm (up (up a)))).allEBound top
  apply (((y.weaken _).mp ((x.weaken _).mp (.hyp .here))).intro).enlarge <;> decide +kernel

private theorem renameMem {G H : Ctx} (ρ : VariableRenaming G H) (u v : I G) :
    (mem u v).renameFree ρ = mem (ρ u) (ρ v) := by
  rw [show Formula.renameFree (σ := language) ρ (mem u v) =
      inst (mem u v) (VariableSubstitution.of_renaming ρ)
    from (Formula.substituteMapped_of_renaming _ _).symm,mem,subst_quotientMember]
  rfl

private theorem shift : (classLaw test).weakenFree Kind.raw =
    (entry.iff (keep .here (up (up a)) (up (up b)))).forallFreeTop Kind.raw := by
  rw [classLaw,weaken_forall]
  apply congrArg (Formula.forallFreeTop (σ := language) Kind.raw)
  refine congrArg₂ Formula.iff rfl (congrArg₂ Formula.conj rfl ?_)
  change ((mem .here (up .here : I (.raw :: B))).renameFree
    (VariableRenaming.lift (VariableRenaming.weaken Kind.cls))).renameFree
    (VariableRenaming.lift (VariableRenaming.weaken Kind.raw)) = _
  rw [renameMem,renameMem]
  rfl

private theorem atClass : Deduction check (entry.iff (keep .here (up (up a)) (up (up b))))
    5961 120 := by
  have d : Deduction classified (classLaw test) 0 0 := .hyp .here
  have q := (d.lift .raw).weaken issued
  rw [shift] at q
  apply (Local.Owner.opened q).enlarge <;> decide +kernel

open private Local.Owner.compare from Q5Bounds.Q5.Lower.Frontend.CodeOwnerLogic

private theorem atPoint : Deduction check (point .here (up (up a)) (up (up b)) (up .here))
    5961 150 := by
  have h : Deduction opened issued 0 0 := .hyp .here
  obtain ⟨p,pr,ph⟩ := Local.Owner.opened h.right
  obtain ⟨q,qr,qh⟩ := atClass
  obtain ⟨r,rr,rh⟩ := h.left.lift .raw
  obtain ⟨s,sr,sh⟩ := marked
  refine ⟨Local.Owner.compare p q r s,?_,?_⟩
  · simp only [Local.Owner.compare,rank_iffI,rank_andI,rank_forward,rank_backward,rank_left,
      rank_right,Proof.rank,max_le_iff]
    repeat' apply And.intro
    all_goals first | exact qr | exact sr | exact pr.trans (by decide +kernel) |
      exact rr.trans (by decide +kernel) | decide +kernel
  · simp only [Local.Owner.compare,height_iffI,height_andI,height_forward,height_backward,
      height_left,height_right,height]
    repeat' first | apply max_le | apply Nat.succ_le_succ
    all_goals first | exact ph.trans (by decide) | exact qh.trans (by decide) | exact rh.trans (by decide) | exact sh.trans (by decide) | decide

private theorem byTest {q : Form B}
    (d : Deduction classified (q.weakenFree Kind.cls) 5961 160)
    (kq : formulaRank q ≤ 2520) : Deduction base q 5961 164 := by
  obtain ⟨u,ur,uh⟩ := d
  refine ⟨Proof.classCase test u,?_,?_⟩
  · apply (rank_classCase u).trans
    have kt : formulaRank test ≤ 100 := by decide +kernel
    have l : B.length ≤ 20 := by decide +kernel
    omega
  · rw [height_classCase]
    have l : B.length ≤ 20 := by decide +kernel
    have m : 2 * (Kind.raw :: Kind.raw :: Uniform.inputScope).length + base.length ≤ 100 := by decide +kernel
    omega

abbrev issuedLaw : Form T := law (up a) (up b) .here

theorem select : Deduction base (claim.existsFreeTop Kind.raw) 5961 164 := by
  apply byTest
  · have e : Formula.weakenFree (σ:=language) Kind.cls (claim.existsFreeTop Kind.raw : Form B) =
        Formula.existsFreeTop (σ:=language) Kind.raw issuedLaw := by
      change (Formula.existsFreeTop (σ:=language) Kind.raw claim).renameFree
        (VariableRenaming.weaken Kind.cls) = _
      rw [Q5Bounds.Frontend.Sets.rename_exists,claim,law,rename_forall]
      apply congrArg (Formula.existsFreeTop (σ:=language) Kind.raw)
      apply congrArg (Formula.forallFreeTop (σ:=language) Kind.raw)
      refine congrArg₂ Formula.iff rfl (congrArg₂ Formula.conj rfl ?_)
      change (mem .here (up (up .here) : I (.raw :: .raw :: B))).renameFree
        (VariableRenaming.lift (VariableRenaming.lift (VariableRenaming.weaken Kind.cls))) = _
      rw [renameMem]
      rfl
    rw [e]
    obtain ⟨p,pr,ph⟩ := issue
    obtain ⟨q,qr,qh⟩ := atPoint.allI
    refine ⟨p.exE q.exIHere,?_,?_⟩
    · erw [rank_exE,rank_exIHere]
      have rk : q.rank ≤ 5961 := qr.trans (by decide +kernel)
      simp only [max_le_iff]
      repeat' apply And.intro
      all_goals first | exact pr | exact rk | decide +kernel
    · erw [height_exE,height_exIHere]
      omega
  all_goals decide +kernel

end Q5Bounds.Frontend.SetProof.RawMeet
end
