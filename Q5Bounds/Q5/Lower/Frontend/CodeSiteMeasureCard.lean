import Q5Bounds.Q5.Lower.Frontend.CodeSiteMeasureCardOrdinal
import Q5Bounds.Q5.Lower.Frontend.CodeSiteMeasureCardPure
import Q5Bounds.Q5.Lower.Frontend.CodeSiteMeasureFirstEdge

/-! # The cardinal at the first checked index

The equality and induction instances already used in ordinal comparison
give irreflexivity. The comparison of the two graphs needs no new
induction instance.
-/
noncomputable section
namespace Q5Bounds.Frontend.SetProof.Search.Reflection.Operation.Forward.Joint.Lookup.Listing.Checked
open Q5Bounds.Q5.Lower
open LaverWA0 VonNeumannArithmetic
open Q5Bounds.Theory (ordinalFormula)
open CodeInduction
open Superhuge (uncountableCardinal)
open SetArithmetic (rename two)
open GraphKit (depth)
open Q5Bounds.Frontend.SetProof.Order (closed)
open Measure (Pr R take specialize)
open Measure.Pinned (targetSite validAt)
open Line.Ground (inductionF)
open Measure.Seed.Support.Pick.Comparison (Logic contrast reverseLaw outer universal innerAt outerAt)
open Force (Pf T Site tr checkAt named Bundle)
open Prepared.Bearing.HeadSite (expanded)
open private basis from Q5Bounds.Q5.Lower.Frontend.CodeSiteRankDown
open private Force.trRename from Q5Bounds.Q5.Lower.Frontend.CodeSetForceProof

variable {n : Nat} {Γ : List (HF.Formula n)} {w : Site n}
  {p W M : Fin n} {ρ : Fin 7 → Fin n} {α : Fin 19 → Fin n} {ps : List (HF.Formula 5)}

namespace Card

def tests : List (HF.Formula 7) :=
  [closed 7 Order.eqRefl,closed 7 Order.eqSymm,closed 7 Order.eqTrans,closed 7 Order.eqMem,
   closed 7 GroundMatrix.Equality.extF,closed 7 reverseLaw,rename (two 0 1) (inductionF outer),
   ordinalFormula 1,numbersBelow 1,.mem 1 2,moves 1 2]

private theorem env : Logic tests :=
  ⟨⟨List.get_mem tests (0 : Fin 11),List.get_mem tests (1 : Fin 11),
    List.get_mem tests (2 : Fin 11),List.get_mem tests (3 : Fin 11)⟩,
    take (List.get_mem tests (4 : Fin 11)),take (List.get_mem tests (5 : Fin 11))⟩

private theorem trace : Pr tests (uncountableCardinal 1) 600 := by
  have ord : Pr tests (ordinalFormula 1) 0 := take (List.get_mem tests (7 : Fin 11))
  have omegaSet : Pr tests (numbersBelow 1) 0 := take (List.get_mem tests (8 : Fin 11))
  have edge : Pr tests (.mem 1 2) 0 := take (List.get_mem tests (9 : Fin 11))
  have lift : Pr tests (moves 1 2) 0 := take (List.get_mem tests (10 : Fin 11))
  have all := universal (x:=0) (y:=1) env (take (List.get_mem tests (6 : Fin 11)))
  have irr : Pr tests (contrast 1) 279 := specialize all 1 (by decide)
  have init := noBijection env ord (Measure.pad (irr.left (by decide)) (by decide)) edge lift
  exact Measure.pad (ord.andI (omegaSet.andI init (by decide +kernel))
    (by decide +kernel)) (by decide)

private theorem sizes : ∀ q ∈ tests, depth q ≤ 2^220 := by
  simp only [tests,List.forall_mem_cons,List.not_mem_nil,IsEmpty.forall_iff,implies_true,and_true]
  decide +kernel

attribute [local irreducible] tr checkAt

private theorem useClosed {q : HF.Formula 0} (a : Pf Γ (tr w p Fin.elim0 q) (318*T+100)) :
    Pf Γ (tr w p ρ (closed 7 q)) (318*T+100) := by
  rw [closed,Force.trRename,show ρ ∘ Fin.elim0 = (Fin.elim0 : Fin 0 → Fin n)
    from funext (fun j => j.elim0)]
  exact a

theorem assemble (A : Foundation.Data Γ w) (C : Decide.NameClosure Γ w)
    (E : Order.EqEnv Γ)
    (r : GroundRules.Ready Γ Measure.Seed.Support.Pick.Comparison.rules)
    (v : Pf Γ (Force.valid w p) T)
    (names : ∀ j, Pf Γ (named w (ρ j)) 512)
    (ord : Pf Γ (tr w p ρ (ordinalFormula 1)) (62*T))
    (nums : Pf Γ (tr w p ρ (numbersBelow 1)) (68*T))
    (edge : Pf Γ (tr w p ρ (.mem 1 2)) (318*T+100))
    (lift : Pf Γ (tr w p ρ (moves 1 2)) (318*T)) :
    Pf Γ (tr w p ρ (uncountableCardinal 1)) (318*T+12200) := by
  have eq : ForcedUnique.Equalities Γ w p (318*T+100) :=
    ForcedUnique.equalities A C v (by decide)
  have b : Bundle.Ready Γ w p ρ tests (318*T+100) := by
    refine ⟨⟨fun q m => ?_⟩,v,fun j => Force.pad (names j) (by decide)⟩
    simp only [tests,List.mem_cons,List.not_mem_nil,or_false] at m
    rcases m with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
    · exact useClosed eq.refl
    · exact useClosed eq.symm
    · exact useClosed eq.trans
    · exact useClosed eq.mem
    · exact useClosed eq.ext
    · exact Force.pad (innerAt A E r ρ p) (by decide)
    · exact Force.pad (outerAt A E r ρ p) (by decide)
    · exact Force.pad ord (by decide)
    · exact Force.pad nums (by decide)
    · exact edge
    · exact Force.pad lift (by decide)
  exact Force.pad (b.force trace le_rfl sizes A.order (by decide)) (by decide)

end Card

attribute [local irreducible] tr checkAt

theorem cardAt {θ : Fin n} (e : Force.extend α (expanded (target (site (Funded.inputs ps)))) Γ)
    (un : Universe Γ α (ρ 0) W M)
    (names : ∀ j, Pf Γ (named (targetSite α) (ρ j)) 512)
    (ck : Pf Γ (checkAt (ρ 1) (α 6)) 512)
    (kl : Pf Γ (.mem (α 6) θ) 950) (cl : Pf Γ (checkAt (ρ 2) θ) 0)
    (move : Pf Γ (tr (targetSite α) (α 13) ρ (moves 1 2)) (318*T)) :
    Pf Γ (tr (targetSite α) (α 13) ρ (uncountableCardinal 1)) (318*T+12200) := by
  have r : GroundRules.Ready Γ Measure.Seed.Support.Pick.Comparison.rules :=
    fun a h => BoundedName.receipt e (Funded.comparisonPaid a h) a List.mem_cons_self
  have col := collectionInputs
    (Operation.base (full (Forward.Joint.augment (baseList (site (Funded.inputs ps))))))
  have edge := Measure.Seed.Support.firstEdgeAtHead ρ e col (validAt e) (Force.pad kl (by decide)) ck cl
  exact Card.assemble (basis e) un.closure un.data.low.ground.equality r (validAt e) names
    (Card.ordinalAt (ρ:=ρ) e un (names 1) ck) (Card.numbersAt (ρ:=ρ) e un ck)
    (Force.pad edge (by decide)) move

end Q5Bounds.Frontend.SetProof.Search.Reflection.Operation.Forward.Joint.Lookup.Listing.Checked
end
