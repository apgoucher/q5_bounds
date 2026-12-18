import Q5Bounds.Q5.Lower.Frontend.CodeUnionEncode

/-! # Retaining the registered collection rule of the outer declaration -/
noncomputable section
namespace Q5Bounds.Frontend.SetProof.RawCollect
open Q5Bounds.Q5.Lower
open LaverWA0 YesMetaZFC.Logic YesMetaZFC.Logic.FirstOrder
open CutoffCompactness ScopeCalculus MoveLive
open Source (Deduction)
open Source.Forcing.Realize.Critical
open CodeInduction CodeInduction.Quot
open RawAccessibleNames (guard)
open Proof
open RawUnion (Idx lower)
open Graph (C up coded edgeRank codedRank)
open Compose (atRaw rCoord rEdge rConj rIff rImp)
open Merge (liftC)
open Force (K Pf)
open GraphKit (ambient depth)
open ForcedFinish.Link (quantified both)
open ForcedFinish.Link.Accept.Natural (ambientCost shift)
variable {F : Ctx} {Γ : Assumptions F} {G : Ctx} {k d n : Nat}
  {x y z a b t w u v : Idx F} {c l : C F}
  {P : HF.Formula (n+2)} {σ : Fin n → Idx F}

open GraphKit
open GraphSetup (names)
open private Q5Bounds.Frontend.Sets.rename_exists from Q5Bounds.Frontend.Sets
open private Q5Bounds.Frontend.Source.Forcing.Realize.Critical.project enter from
  Q5Bounds.Q5.Lower.Frontend.CodeGraph

def sequent (c : C F) (x b : Idx F) :=
  ((lower x b).conj (choice c x)).imp (low c x b)

def one (c : C F) (b : Idx F) : Form F :=
  (sequent (up c) .here (up b)).forallFreeTop Kind.raw

def unary (l : C F) (x b : Idx F) :=
  (lit x b).iff ((lower x b).conj (belongs (nm x) (.fvar l)))

def members (l : C F) (b : Idx F) : Form F :=
  (unary (up l) .here (up b)).forallFreeTop Kind.raw

def packet (a : Idx F) (l c : C F) (b : Idx F) :=
  (lower a b).conj ((members l b).conj (one c b))

def issue (a : Idx F) (l c : C F) : Form F :=
  (packet (up a) (up l) (up c) .here).existsFreeTop Kind.raw

def scheme (F : Ctx) : Form F :=
  (((issue (liftC (liftC .here)) (liftC .here) .here).forallFreeTop Kind.cls).forallFreeTop
    Kind.cls).forallFreeTop Kind.raw

theorem rChoice (ρ : VariableRenaming F G) (c : C F) (x : Idx F) :
    (choice c x).renameFree ρ = choice (ρ c) (ρ x) := by
  rw [choice,Q5Bounds.Frontend.Sets.rename_exists,rEdge]; rfl

theorem rLow (ρ : VariableRenaming F G) (c : C F) (x b : Idx F) :
    (low c x b).renameFree ρ = low (ρ c) (ρ x) (ρ b) := by
  rw [low,Q5Bounds.Frontend.Sets.rename_exists,rConj,rEdge]; rfl

theorem rSequent (ρ : VariableRenaming F G) (c : C F) (x b : Idx F) :
    (sequent c x b).renameFree ρ = sequent (ρ c) (ρ x) (ρ b) := by
  rw [sequent,rImp,rConj,rChoice,rLow]; rfl

theorem rPacket (ρ : VariableRenaming F G) (a : Idx F) (l c : C F) (b : Idx F) :
    (packet a l c b).renameFree ρ = packet (ρ a) (ρ l) (ρ c) (ρ b) := by
  rw [packet,rConj,rConj,one,rename_forall,rSequent]; rfl

theorem rScheme (ρ : VariableRenaming F G) : (scheme F).renameFree ρ = scheme G := by
  rw [scheme,rename_forall,rename_forall,rename_forall,issue,
    Q5Bounds.Frontend.Sets.rename_exists,rPacket]; rfl

theorem packetRank (a : Idx F) (l c : C F) (b : Idx F) :
    formulaRank (packet a l c b) ≤ 100 := by
  have m : formulaRank (members l b) ≤ 10 := of_decide_eq_true rfl
  have r : formulaRank (lower a b) = 0 := rfl
  have s : formulaRank (lower .here (up b)) = 0 := rfl
  have t : formulaRank (lower .here (up (up b))) = 0 := rfl
  simp only [packet,one,sequent,choice,low,formulaRank,formulaRank_all,
    formulaRank_ex,edgeRank,r,s,t,sortRank]
  omega

private abbrev shell (a : Form (.raw :: Outer.inputs)) : Form names :=
  (((a.existsFreeTop Kind.raw).forallFreeTop Kind.cls).forallFreeTop Kind.cls).forallFreeTop Kind.raw

private def narrow {Γ : Assumptions names} {a b c r e : Form (.raw :: Outer.inputs)}
    (d : Proof Γ (shell (a.conj (b.conj (r.conj (c.conj e)))))) :
    Proof Γ (shell (a.conj (b.conj c))) := by
  let w := (((((d.lift .raw).allEHere).lift .cls).allEHere).lift .cls).allEHere
  refine .allI (.allI (.allI (w.exE ?_)))
  let p := a.conj (b.conj (r.conj (c.conj e)))
  let Δ := p :: liftHyps .raw (liftHyps .cls (liftHyps .cls (liftHyps .raw Γ)))
  have v : Proof Δ p := .hyp .here
  exact (v.left.andI (v.right.left.andI v.right.right.right.left)).exIHere

private theorem dist (a b c : Nat) : max a b + c = max (a+c) (b+c) := by omega

set_option maxHeartbeats 650000 in
private theorem narrowCost {Γ : Assumptions names} {a b c r e : Form (.raw :: Outer.inputs)}
    (k : formulaRank (a.conj (b.conj (r.conj (c.conj e)))) ≤ 5900)
    (d : Deduction Γ (shell (a.conj (b.conj (r.conj (c.conj e))))) 5961 105) :
    Deduction Γ (shell (a.conj (b.conj c))) 5961 128 := by
  obtain ⟨u,ru,hu⟩ := d
  refine ⟨narrow u,?_,?_⟩
  · simp only [formulaRank,max_le_iff] at k
    simp only [narrow,Proof.rank,rank_exE,rank_exIHere,rank_andI,rank_left,
      rank_right,rank_allEHere,rank_lift,formulaRank_all,formulaRank_ex,
      formulaRank,sortRank,dist,max_le_iff]
    repeat' apply And.intro
    all_goals omega
  · simp only [narrow,height,height_exE,height_exIHere,height_andI,height_left,
      height_right,height_allEHere,height_lift]
    omega

abbrev Issuing (Γ : Assumptions F) (d : Nat) := Deduction Γ (scheme F) 5961 d

set_option maxHeartbeats 800000 in
theorem startIssuing : Issuing context 131 := by
  have ht : Outer.test ∈ GraphKit.standard requests := List.mem_append_right _ (.head _)
  have d : Deduction (assumptions (GraphKit.standard requests)) Outer.test.statement 5961 105 :=
    Q5Bounds.Frontend.Source.Forcing.Realize.Critical.project ⟨_,ht,rfl⟩
  have k : formulaRank (ScopedFinite.OuterScheme.packet Outer.subject Outer.desc [Outer.binary]) ≤ 5900 :=
    (ScopedFinite.OuterScheme.packetRank ..).trans (by decide +kernel)
  have h : Deduction (assumptions (GraphKit.standard requests)) (scheme names) 5961 128 :=
    narrowCost k d
  have j := enter h
  rw [Compose.weaken,rScheme] at j
  exact j

theorem liftIssue (h : Issuing Γ d) (s : Kind) : Issuing (liftHyps s Γ) (d+1) := by
  have g := h.lift s
  rw [Compose.weaken,rScheme] at g
  exact g

theorem rIssue (ρ : VariableRenaming F G) (a : Idx F) (l c : C F) :
    (issue a l c).renameFree ρ = issue (ρ a) (ρ l) (ρ c) := by
  rw [issue,Q5Bounds.Frontend.Sets.rename_exists,rPacket]; rfl

def subCls (x : C F) : VariableRenaming (.cls :: F) F := fun {_} i =>
  match i with
  | .here => x
  | .there j => j

theorem atCls (p : Form (.cls :: F)) (x : C F) :
    p.instantiateFreeTop (.fvar x) = p.renameFree (subCls x) := by
  rw [show p.renameFree (subCls x) =
      inst p (VariableSubstitution.of_renaming (subCls x))
      from (Formula.substituteMapped_of_renaming _ _).symm]
  simp only [inst,Formula.substituteFree,Substitution.free_map,Formula.instantiateFreeTop,
    Substitution.instantiateFreeTop,Formula.substitute]
  congr 1
  funext s i
  cases i <;> rfl

theorem issueRank (a : Idx F) (l c : C F) :
    formulaRank (issue a l c) ≤ 100 := by
  rw [issue,formulaRank_ex]
  exact max_le (by decide) (packetRank ..)

theorem issueAt (h : Issuing Γ d) (a : Idx F) (l c : C F) :
    Deduction Γ (issue a l c) 5961 (d+3) := by
  have s : Deduction Γ (((issue (liftC (liftC a)) (liftC .here) .here).forallFreeTop
        Kind.cls).forallFreeTop Kind.cls) 5961 (d+1) := by
    unfold Issuing scheme at h
    have t := h.allE (nm a)
    rw [atRaw,rename_forall,rename_forall,rIssue] at t
    apply t.enlarge _ le_rfl
    rw [formulaRank_all,formulaRank_all]
    exact max_le le_rfl ((Nat.add_le_add_right (issueRank ..) 7).trans (by decide))
  have u : Deduction Γ ((issue (liftC a) (liftC l) .here).forallFreeTop Kind.cls) 5961 (d+2) := by
    have t := s.allE (.fvar l)
    rw [atCls,rename_forall,rIssue] at t
    apply t.enlarge _ le_rfl
    rw [formulaRank_all]
    exact max_le le_rfl ((Nat.add_le_add_right (issueRank ..) 5).trans (by decide))
  have t := u.allE (.fvar c)
  rw [atCls,rIssue] at t
  apply t.enlarge _ le_rfl
  exact max_le le_rfl ((Nat.add_le_add_right (issueRank ..) 3).trans (by decide))

end Q5Bounds.Frontend.SetProof.RawCollect
end
