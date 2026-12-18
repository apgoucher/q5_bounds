import Q5Bounds.Q5.Lower.Frontend.CodeUnionLiteral
import Q5Bounds.Q5.Lower.Frontend.CodeUnionSeparation
import Q5Bounds.Q5.Lower.Frontend.CodeFoundationOpen

/-! # Ground Separation for the history path predicates

The element is slot 0 of the predicate. The open scheme uses slot 0
for the bounding set, followed by the remaining predicate arguments.

The parameter δ measures additional predicate depth beyond 1000.
Each such layer costs at most four ranks and twelve steps of equality
transport. Setting δ to zero recovers the original small-instance bounds.
-/
noncomputable section
namespace Q5Bounds.Frontend.SetProof.PathSeparate
open Q5Bounds.Q5.Lower
open LaverWA0 YesMetaZFC.Logic YesMetaZFC.Logic.FirstOrder
open CutoffCompactness ScopeCalculus MoveLive
open Source (Deduction)
open Source.Forcing.Realize.Critical
open CodeInduction CodeInduction.Quot
open RawAccessibleNames (guard)
open Proof
open RawUnion (Idx lower)
open Graph (C up litRank)
open Compose (atRaw rConj rIff)
open Merge (liftC)
open GraphKit (ambient depth)
open ForcedFinish.Link (quantified both)
open ForcedFinish.Link.Accept.Natural (ambientCost shift)
open RawSeparate (atArg argShift)
open RawCollect (Inputs guardRank)
open private fwd iffIntro raiseRef from Q5Bounds.Q5.Lower.Frontend.CodeCoordOrder
variable {δ : Nat} {F G : Ctx} {Γ : Assumptions F} {k n d : Nat}
  {x y a b t : Idx F} {l : C F} {P : HF.Formula (n+1)} {σ : Fin n → Idx F}

open private Q5Bounds.Frontend.Sets.rename_exists from Q5Bounds.Frontend.Sets
open RawCollect (packet memberAt lowerRank)

def select (P : HF.Formula (n+1)) (σ : Fin n → Idx F) (a x : Idx F) :=
  (lit x a).conj (atArg P σ x)

def point (P : HF.Formula (n+1)) (σ : Fin n → Idx F) (a b x : Idx F) :=
  (lit x b).iff (select P σ a x)

def owner (P : HF.Formula (n+1)) (σ : Fin n → Idx F) (a b : Idx F) : Form F :=
  (point P (up ∘ σ) (up a) (up b) .here).forallFreeTop Kind.raw

def law (P : HF.Formula (n+1)) (σ : Fin n → Idx F) (a : Idx F) (l : C F) : Form F :=
  ((belongs top (.fvar (up l))).iff (select P (up ∘ σ) (up a) .here)).forallFreeTop Kind.raw

def result (P : HF.Formula (n+1)) (σ : Fin n → Idx F) (a : Idx F) :=
  owner P (up ∘ σ) (up a) .here

theorem argRank (p : depth P ≤ (1000+δ)) (σ : Fin n → Idx F) (x : Idx F) :
    formulaRank (atArg P σ x) ≤ (4018+4*δ) :=
  (ambientCost P _).trans (by omega)

theorem selectRank (p : depth P ≤ (1000+δ)) (σ : Fin n → Idx F) (a x : Idx F) :
    formulaRank (select P σ a x) ≤ (4020+4*δ) := by
  have h := argRank p σ x
  simp only [select,formulaRank,litRank]
  omega

theorem pointRank (p : depth P ≤ (1000+δ)) (σ : Fin n → Idx F) (a b x : Idx F) :
    formulaRank (point P σ a b x) ≤ (4030+4*δ) := by
  have h := selectRank p σ a x
  simp only [point,formulaRank,litRank]
  omega

theorem ownerRank (p : depth P ≤ (1000+δ)) (σ : Fin n → Idx F) (a b : Idx F) :
    formulaRank (owner P σ a b) ≤ (4032+4*δ) := by
  have r := pointRank p (up ∘ σ) (up a) (up b) .here
  rw [owner,formulaRank_all]; omega

theorem rSelect (ρ : VariableRenaming F G) (P : HF.Formula (n+1))
    (σ : Fin n → Idx F) (a x : Idx F) :
    (select P σ a x).renameFree ρ = select P (fun i => ρ (σ i)) (ρ a) (ρ x) := by
  refine congrArg₂ Formula.conj rfl ?_
  refine Eq.trans (Formula.substituteMapped_of_renaming ρ (atArg P σ x)).symm ?_
  change inst (ambient P (Fin.cases (nm x) (nm ∘ σ))) (VariableSubstitution.of_renaming ρ) = _
  rw [Local.substAmbient]
  exact congrArg (ambient P) (funext (Fin.cases rfl fun _ => rfl))

theorem rPoint (ρ : VariableRenaming F G) (P : HF.Formula (n+1))
    (σ : Fin n → Idx F) (a b x : Idx F) :
    (point P σ a b x).renameFree ρ =
      point P (fun i => ρ (σ i)) (ρ a) (ρ b) (ρ x) := by
  rw [point,rIff,rSelect]; rfl

theorem rOwner (ρ : VariableRenaming F G) (P : HF.Formula (n+1))
    (σ : Fin n → Idx F) (a b : Idx F) :
    (owner P σ a b).renameFree ρ = owner P (fun i => ρ (σ i)) (ρ a) (ρ b) := by
  rw [owner,rename_forall,rPoint]; rfl

theorem rLaw (ρ : VariableRenaming F G) (P : HF.Formula (n+1))
    (σ : Fin n → Idx F) (a : Idx F) (l : C F) :
    (law P σ a l).renameFree ρ = law P (fun i => ρ (σ i)) (ρ a) (ρ l) := by
  rw [law,rename_forall,rIff,rSelect]; rfl

theorem pushMax (a b c : Nat) : max a b + c = max (a+c) (b+c) := by omega

private theorem lawAt (p : depth P ≤ (1000+δ)) (cl : Ref Γ (law P σ a l)) (x : Idx F) :
    Deduction Γ ((belongs (nm x) (.fvar l)).iff (select P σ a x)) (6000+4*δ) 1 := by
  have h := Deduction.hyp cl
  unfold law at h
  have i := h.allE (nm x)
  rw [atRaw,rIff,rSelect] at i
  apply i.enlarge _ le_rfl
  have t := selectRank p (up ∘ σ) (up a) .here
  simp only [formulaRank,rank_belongs,pushMax,max_le_iff]; omega

private theorem pointAt (p : depth P ≤ (1000+δ)) (cl : Ref Γ (law P σ a l))
    (f : Ref Γ (packet a l l b)) (o : RawUnion.OrderTests Γ 160) (x : Idx F) :
    Deduction Γ (point P σ a b x) (6000+4*δ) 180 := by
  have m := memberAt f x
  unfold RawCollect.unary at m
  have w := lawAt p cl x
  have su := selectRank p σ a x
  have out : Deduction Γ ((lit x b).imp (select P σ a x)) (6000+4*δ) 20 := by
    have h : Deduction (lit x b :: Γ) (lit x b) 0 0 := .hyp .here
    have z := ((fwd m).weaken (lit x b)).mp h
    apply (((fwd w).weaken _).mp z.right).intro.enlarge _ (by decide)
    simp only [formulaRank,rank_belongs,lowerRank,litRank,pushMax,max_le_iff]; omega
  have inn : Deduction Γ ((select P σ a x).imp (lit x b)) (6000+4*δ) 175 := by
    have s : Deduction (select P σ a x :: Γ) (select P σ a x) 0 0 := .hyp .here
    have y : Deduction Γ ((lit x a).imp (lower x a)) 5961 162 := by
      apply ((o.down.allEBound (nm a)).allEBound (nm x)).enlarge <;> exact of_decide_eq_true rfl
    have z : Deduction Γ ((lower x a).imp ((lower a b).imp (lower x b))) 5961 163 := by
      apply (((o.trans.allEBound (nm b)).allEBound (nm a)).allEBound (nm x)).enlarge
        <;> exact of_decide_eq_true rfl
    have ab : Deduction Γ (lower a b) 100 1 := by
      have u := Deduction.hyp f
      unfold packet at u
      apply u.left.enlarge _ le_rfl
      simp only [formulaRank,RawCollect.membersRank,RawCollect.oneRank,lowerRank]
      decide
    have v := ((z.weaken _).mp ((y.weaken _).mp s.left)).mp (ab.weaken _)
    have t := (w.backward.weaken _).mp s
    apply ((m.backward.weaken _).mp (v.andI t)).intro.enlarge _ (by decide)
    have r := argRank p σ x
    simp only [formulaRank,rank_belongs,lowerRank,litRank,select,pushMax,max_le_iff]; omega
  apply (iffIntro out inn).enlarge _ (by decide)
  simp only [formulaRank,litRank,pushMax,max_le_iff]; omega

private theorem issueOwner (h : Inputs Γ d) (ed : d ≤ 40)
    (p : depth P ≤ (1000+δ)) (cl : Ref Γ (law P σ a l)) :
    Deduction Γ ((result P σ a).existsFreeTop Kind.raw) (6000+4*δ) 192 := by
  let q := packet (up a) (up l) (up l) (.here : Idx (.raw :: F))
  let Δ := q :: liftHyps .raw Γ
  have r := raiseRef cl
  rw [Compose.weaken,rLaw] at r
  have o := (h.push .raw q).order.lift
  have u : RawUnion.OrderTests (liftHyps .raw Δ) 160 :=
    ⟨o.down.enlarge le_rfl (by omega),o.trans.enlarge le_rfl (by omega)⟩
  have i : Ref Δ (law P (up ∘ σ) (up a) (up l)) := .there r
  have j := raiseRef i
  rw [Compose.weaken,rLaw] at j
  have k : Ref Δ q := .here
  have t := pointAt p j (RawCollect.raisePacket k) u .here
  have g : Deduction Δ (result P σ a) (6000+4*δ) 181 := by
    apply t.allI.enlarge _ le_rfl
    have s := pointRank p (up ∘ (up ∘ σ)) (up (up a)) (up (.here : Idx (.raw :: F))) .here
    exact max_le le_rfl ((Nat.add_le_add_right s 2).trans (by omega))
  obtain ⟨x,xr,xh⟩ := g
  have rk : formulaRank (result P σ a) ≤ (4032+4*δ) := ownerRank p _ _ _
  have y : Deduction Δ (((result P σ a).existsFreeTop Kind.raw : Form F).weakenFree Kind.raw)
      (6000+4*δ) 182 := by
    refine ⟨x.exIHere,?_,?_⟩
    · erw [rank_exIHere]; simp only [sortRank,pushMax,max_le_iff]; omega
    · erw [height_exIHere]; omega
  have v := RawCollect.issueAt h.issue a l l
  unfold RawCollect.issue at v
  apply (v.exE (q:=(result P σ a).existsFreeTop Kind.raw) y).enlarge _ (by omega)
  have r : formulaRank q ≤ 100 := RawCollect.packetRank ..
  unfold q at r
  rw [formulaRank_ex]
  simp only [sortRank,pushMax,max_le_iff]; omega

/-- The fresh literal set contains exactly the selected children. -/
theorem restrict (h : Inputs Γ d) (ed : d ≤ 38)
    (small : F.length ≤ 20) (short : Γ.length ≤ 20)
    (p : depth P ≤ (1000+δ)) (σ : Fin n → Idx F) (a : Idx F) :
    Deduction Γ ((result P σ a).existsFreeTop Kind.raw) (6000+4*δ) 196 := by
  let body := select P (up ∘ σ) (up a) .here
  have c : classLaw body = law P (liftC ∘ σ) (liftC a) .here := by
    unfold body
    rw [classLaw,underParam,rSelect]; rfl
  have w : Deduction (classLaw body :: liftHyps .cls Γ)
      (((result P σ a).existsFreeTop Kind.raw : Form F).weakenFree Kind.cls) (6000+4*δ) 192 := by
    rw [c,Compose.weaken,Q5Bounds.Frontend.Sets.rename_exists,result,rOwner]
    exact issueOwner (h.push .cls _) (by omega) p (l:=.here) (a:=liftC a)
      (σ:=liftC ∘ σ) .here
  obtain ⟨t,r,e⟩ := w
  refine ⟨Proof.classCase body t,?_,?_⟩
  · apply (rank_classCase t).trans
    have x : formulaRank body ≤ (4020+4*δ) := selectRank p _ _ _
    have y : formulaRank (result P σ a) ≤ (4032+4*δ) := ownerRank p _ _ _
    rw [formulaRank_ex]
    simp only [sortRank,pushMax,max_le_iff]; omega
  · rw [height_classCase]; omega


end Q5Bounds.Frontend.SetProof.PathSeparate
end
