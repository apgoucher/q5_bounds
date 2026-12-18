import Q5Bounds.Q5.Lower.Frontend.ForcingGraphWide
import Q5Bounds.Q5.Lower.Frontend.CodeUnionSeparation

/-! # Closure and totality on the literal domain of the graph

First use the order tests and heredity before the deeper row scopes.
The two resulting universal deductions can be carried under any number
of binders without repeating the derivation of the child guard. -/
noncomputable section
namespace Q5Bounds.Frontend.SetProof.GraphCollect.Stored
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
open Compose (atRaw rConj rIff rImp rEp)
open GraphKit (ambient depth)
open ForcedFinish.Link.Accept.Natural (ambientCost)
open ForcedFinish.Link (both quantified)
open VonNeumannArithmetic (ordered entry)
open SetArithmetic (three)
open Force (K Pf)
variable {F : Ctx} {Γ : Assumptions F} {G : Ctx} {k d e n : Nat}
  {x y z u v w t p a b : Idx F} {g : C F}

open RawCollect (guardRank)
open private fwd from Q5Bounds.Q5.Lower.Frontend.CodeCoordOrder

open private grow rawParts from Q5Bounds.Q5.Lower.Frontend.ForcingGraphEdgeBackRow

open RawUnion (lower)
open private Q5Bounds.Frontend.Sets.rename_exists from Q5Bounds.Frontend.Sets

def transitiveA (a : Idx F) : Form F :=
  (((lit (xSlot F) (twice a)).imp ((lit .here (xSlot F)).imp
    (lit .here (twice a)))).forallFreeTop Kind.raw).forallFreeTop Kind.raw

theorem rTransitiveA (ρ : VariableRenaming F G) (a : Idx F) :
    (transitiveA a).renameFree ρ = transitiveA (ρ a) := by
  rw [transitiveA,rename_forall,rename_forall]; rfl

def readyA (g : C F) (a : Idx F) : Form F :=
  ((lit .here (up a)).imp ((liveEdge (twice g) (xSlot F) .here).existsFreeTop
    Kind.raw)).forallFreeTop Kind.raw

theorem rReadyA (ρ : VariableRenaming F G) (g : C F) (a : Idx F) :
    (readyA g a).renameFree ρ = readyA (ρ g) (ρ a) := by
  rw [readyA,rename_forall,rImp,Q5Bounds.Frontend.Sets.rename_exists]; rfl

private def sectionRule (a r : Idx F) : Form F :=
  ((lit .here (up a)).iff ((lower .here (up r)).conj (guard top))).forallFreeTop Kind.raw

variable {r : Idx F}

private theorem sectionAt (h : Deduction Γ (sectionRule a r) 100 10) (t : Idx F) :
    Deduction Γ ((lit t a).iff ((lower t r).conj (guard (nm t)))) 100 11 := by
  unfold sectionRule at h
  have p := h.allE (nm t)
  rw [atRaw,rIff,rConj] at p
  exact p.enlarge (of_decide_eq_true rfl) le_rfl

private theorem stepA (h : Deduction Γ (sectionRule a r) 100 10)
    (o : RawUnion.OrderTests Γ 123) (small : F.length ≤ 20) (short : Γ.length ≤ 20)
    (i : Deduction Γ (lit u a) 100 1) (j : Deduction Γ (lit t u) 100 1) :
    Deduction Γ (lit t a) 6000 150 := by
  have low : ∀ (z : Idx F), formulaRank (lower z r) = 0 := fun _ => rfl
  have q : Deduction Γ ((lower u r).conj (guard (nm u))) 100 13 := by
    apply ((fwd (sectionAt h u)).mp i).enlarge _ (by decide)
    simp only [formulaRank,litRank,guardRank,low]; decide
  have p := o.step (b:=r) (d:=20) j (q.left.enlarge (by
    simp only [formulaRank,guardRank,low]; decide) (by decide))
  have m := RawUnion.childGuard (d:=20) small short
    (q.right.enlarge (by simp only [formulaRank,guardRank,low]; decide) (by decide)) j
  apply ((sectionAt h t).backward.mp (p.andI m)).enlarge _ (by decide)
  simp only [formulaRank,litRank,guardRank,low]; decide

private theorem closeA (h : Deduction Γ (sectionRule a r) 100 2)
    (o : RawUnion.OrderTests Γ 110) (small : F.length ≤ 18) (short : Γ.length ≤ 18) :
    Deduction Γ (transitiveA a) 6000 154 := by
  let i := lit (xSlot F) (twice a)
  let j := lit .here (xSlot F)
  let Δ := j :: i :: liftHyps .raw (liftHyps .raw Γ)
  have v : Deduction Δ (sectionRule (twice a) (twice r)) 100 10 := by
    have w := (((h.lift .raw).lift .raw).weaken i).weaken j
    rw [sectionRule,weaken_forall,weaken_forall] at w
    exact w.enlarge le_rfl (by decide)
  have m := (o.lift.lift.weaken i).weaken j
  have y : RawUnion.OrderTests Δ 123 :=
    ⟨m.down.enlarge le_rfl (by decide),m.trans.enlarge le_rfl (by decide)⟩
  have z := stepA (t:=.here) (u:=xSlot F) v y (by simp only [List.length_cons]; omega)
    (by simp only [Δ,liftHyps,List.length_cons,List.length_map]; omega)
    ((Deduction.hyp (.there .here)).enlarge (by decide) (by decide))
    ((Deduction.hyp .here).enlarge (by decide) (by decide))
  apply z.intro.intro.allI.allI.enlarge _ le_rfl
  simp only [i,j,formulaRank,formulaRank_all,litRank]; decide

open Local.GraphDomain (scope packet description covers)

theorem transitiveSource : Deduction scope (transitiveA .here) 6000 154 := by
  have h : Deduction scope packet 0 0 := .hyp .here
  have m : Deduction scope description 100 2 := h.left.enlarge (by decide +kernel) (by decide)
  exact closeA (Γ:=scope) (a:=.here) (r:=.there (.there (.there (.there .here)))) m setupInputs.order
    (by decide +kernel) (by decide +kernel)

theorem sourceEdges : Deduction scope (readyA classKey .here) 100 2 := by
  have h : Deduction scope packet 0 0 := .hyp .here
  have m : Deduction scope covers 100 2 := h.right.right.enlarge (by decide +kernel) le_rfl
  exact m

end Q5Bounds.Frontend.SetProof.GraphCollect.Stored
end
