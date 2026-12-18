import Q5Bounds.Q5.Lower.Frontend.ForcingGraphAssemble
import Q5Bounds.Q5.Lower.Frontend.ForcingGraphTuple
import Q5Bounds.Q5.Lower.Frontend.CodeOwnerReflect

/-! # Reflection at the literal graph domain

Every registered reflection test has one old parameter. Apply the
corresponding unary test at the cutoff before choosing a parameter,
then keep it together with the description of the domain through
the two new declarations and subsequent row openings.
-/
noncomputable section
namespace Q5Bounds.Frontend.SetProof.GraphCollect.Assemble.Reflect
open Q5Bounds.Q5 Q5Bounds.Q5.Lower
open LaverWA0 YesMetaZFC.Logic YesMetaZFC.Logic.FirstOrder
open CutoffCompactness ScopeCalculus MoveLive
open Source (Deduction)
open Source.Forcing.Realize.Critical
open CodeInduction CodeInduction.Quot
open RawAccessibleNames (guard)
open Proof
open RawUnion (Idx)
open Graph (C up litRank)
open Compose (atRaw rConj rIff rImp)
open GraphKit (ambient depth)
open ForcedFinish.Link.Accept.Natural (ambientCost)
open ForcedFinish.Link (both quantified)
open VonNeumannArithmetic (entry)
open Force (K)
variable {F : Ctx} {Γ : Assumptions F} {G : Ctx} {k d e n : Nat}
  {x y z u v w t p a b : Idx F} {g : C F}

open RawCollect (guardRank)
open private fwd from Q5Bounds.Q5.Lower.Frontend.CodeCoordOrder

open private Stored.grow Stored.rawParts from Q5Bounds.Q5.Lower.Frontend.ForcingGraphEdgeBackRow

open RawUnion (lower)
open private Q5Bounds.Frontend.Sets.rename_exists from Q5Bounds.Frontend.Sets

open Stored
open private Stored.sectionRule from Q5Bounds.Q5.Lower.Frontend.ForcingGraphDownBase
open SetArithmetic (two)
open Source.Forcing.Realize (tests)
variable {P : HF.Formula 2} {r : Idx F}

open GraphKit (Clause failureTest standard)
open Uniform (inputScope)

def value (P : HF.Formula 2) (y x : Idx F) := ambient P (two (nm y) (nm x))
def condition (P : HF.Formula 2) (x : Idx F) : Form (.raw :: F) :=
  Local.evidence (guard top) (value P .here (up x))
def atInput (P : HF.Formula 2) (r x : Idx F) : Form F :=
  ((condition P x).existsFreeTop Kind.raw).imp
    (((lower .here (up r)).conj (condition P x)).existsFreeTop Kind.raw)
def everyInput (P : HF.Formula 2) (r : Idx F) : Form F :=
  ((lower .here (up r)).imp (atInput P (up r) .here)).forallFreeTop Kind.raw

theorem valueRank (h : depth P ≤ 574) (y x : Idx F) : formulaRank (value P y x) ≤ 2400 :=
  (ambientCost P _).trans ((Nat.add_le_add_left (Nat.mul_le_mul_left 4 h) _).trans (by decide))

theorem rValue (φ : VariableRenaming F G) (P : HF.Formula 2) (y x : Idx F) :
    (value P y x).renameFree φ = value P (φ y) (φ x) := by
  refine Eq.trans (Formula.substituteMapped_of_renaming φ (value P y x)).symm ?_
  change inst (ambient P (two (nm y) (nm x))) (VariableSubstitution.of_renaming φ) = _
  rw [Local.substAmbient]
  exact congrArg (ambient P) (funext (Fin.cases rfl (Fin.cases rfl fun i => i.elim0)))

theorem rCond (φ : VariableRenaming F G) (P : HF.Formula 2) (x : Idx F) :
    (condition P x).renameFree (VariableRenaming.lift φ) = condition P (φ x) := by
  simp only [condition,Local.evidence,rConj]
  exact congrArg₂ Formula.conj rfl (congrArg Formula.neg
    (congrArg₂ Formula.imp (rValue (VariableRenaming.lift φ) P .here (up x)) rfl))

theorem rAt (φ : VariableRenaming F G) (P : HF.Formula 2) (r x : Idx F) :
    (atInput P r x).renameFree φ = atInput P (φ r) (φ x) := by
  simp only [atInput,rImp,Q5Bounds.Frontend.Sets.rename_exists,rConj]
  rw [rCond φ P x]; rfl

theorem rEvery (φ : VariableRenaming F G) (P : HF.Formula 2) (r : Idx F) :
    (everyInput P r).renameFree φ = everyInput P (φ r) := by
  rw [everyInput,rename_forall,rImp,rAt]; rfl

theorem lowerRank (x y : Idx F) : formulaRank (lower x y) = 0 := rfl

theorem atRank (h : depth P ≤ 574) (r x : Idx F) :
    formulaRank (atInput P r x) ≤ 2450 := by
  have u := valueRank h (.here : Idx (.raw :: F)) (up x)
  simp only [atInput,condition,Local.evidence,formulaRank,formulaRank_ex,sortRank,guardRank,lowerRank]
  omega

theorem eachRank (h : depth P ≤ 574) (r : Idx F) :
    formulaRank (everyInput P r) ≤ 2470 := by
  have u := atRank h (up r) .here
  simp only [everyInput,formulaRank_all,formulaRank,lowerRank]
  omega

def right : Idx inputScope := .there (.there (.there .here))

theorem fromTest (h : depth P ≤ 574) (c : failureTest (.imp P .bot) ∈ standard requests) :
    D context (everyInput P right) 118 := by
  have v : Deduction (liftHyps .raw context)
      ((lower .here (up right)).imp (atInput P (up right) .here)) 5961 110 :=
    Local.Owner.reflectAtOwner P c
  apply v.allI.enlarge _ (by decide)
  have q := atRank h (up right) .here
  simp only [formulaRank,lowerRank,K]
  omega

structure Context (Γ : Assumptions F) (P : HF.Formula 2) (g : C F)
    (a b r : Idx F) (d : Nat) : Prop where
  graph : Lowering Γ g a b d
  size : depth P ≤ 574
  region : D Γ (Stored.sectionRule a r) (d+8)
  test : D Γ (everyInput P r) (d+130)
  live : H Γ b (d+8)

theorem Context.weaken (c : Context Γ P g a b r d) (q : Form F) :
    Context (q::Γ) P g a b r (d+1) :=
  ⟨c.graph.weaken q,c.size,c.region.weaken q,c.test.weaken q,c.live.weaken q⟩

theorem Context.lift (c : Context Γ P g a b r d) :
    Context (liftHyps .raw Γ) P (up g) (up a) (up b) (up r) (d+1) := by
  have h := c.region.lift .raw
  have p := c.test.lift .raw
  rw [Stored.sectionRule,weaken_forall] at h
  rw [Compose.weaken,rEvery] at p
  exact ⟨c.graph.lift,c.size,h,p,c.live.lift .raw⟩

theorem fromDomain (h : depth P ≤ 574) (c : failureTest (.imp P .bot) ∈ standard requests) :
    Context opened P (up classKey) (up .here) .here (up (up right)) 0 := by
  have p := fromTest h c
  have t := p.lift .raw
  rw [Compose.weaken,rEvery] at t
  have u := (t.weaken Local.GraphDomain.packet).lift .raw
  rw [Compose.weaken,rEvery] at u
  have v : Deduction Local.GraphDomain.scope Local.GraphDomain.packet 0 0 := .hyp .here
  have w : D Local.GraphDomain.scope (Stored.sectionRule .here (up right)) 3 :=
    v.left.enlarge (by decide +kernel) (by decide)
  have w' := w.lift .raw
  rw [Stored.sectionRule,weaken_forall] at w'
  have z : Deduction opened (roster classKey .here) 0 0 := .hyp .here
  refine ⟨loweringOpened,h,Stored.grow (w'.weaken _),Stored.grow (u.weaken _),?_⟩
  apply z.left.enlarge _ (by decide)
  have j := rosterRank classKey .here
  change max 0 (formulaRank ((roster classKey .here).imp (guard top))) ≤ K
  rw [formulaRank,guardRank]; unfold K; omega

theorem Context.describe (c : Context Γ P g a b r d) (ed : d ≤ 50) (x : Idx F) :
    D Γ ((lit x a).iff ((lower x r).conj (guard (nm x)))) 100 := by
  have h := c.region
  unfold Stored.sectionRule at h
  have v := h.allE (nm x)
  rw [atRaw,rIff,rConj] at v
  apply v.enlarge (of_decide_eq_true rfl)
  omega

theorem Context.raw (c : Context Γ P g a b r d) (ed : d ≤ 50)
    (s : D Γ (lower x r) 30100) : D Γ (atInput P r x) 30110 := by
  have h := c.test
  unfold everyInput at h
  have v := h.allE (nm x)
  rw [atRaw,rImp,rAt] at v
  apply (v.mp s).enlarge _ (by omega)
  have k := atRank c.size (up r) .here
  simp only [formulaRank,lowerRank,K]; omega

end Q5Bounds.Frontend.SetProof.GraphCollect.Assemble.Reflect
end
