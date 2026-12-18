import Q5Bounds.Q5.Lower.Frontend.CodeSiteMeasureTestReflect
import Q5Bounds.Q5.Lower.Frontend.CodeForcedUniqueEquality

/-! # Reading both coordinates of a forced graph row

The pairs may have different names. Rewrite the ordered-pair formula
across the equality of the names, then use the measure-rank decoding
lemma on the two presentations of the same pair.
-/
noncomputable section
namespace Q5Bounds.Frontend.SetProof.Search.Reflection.Operation.Forward.Joint.Lookup.Listing.SeedTests
open Q5Bounds.Q5.Lower
open LaverWA0 VonNeumannArithmetic
open CodeInduction
open Measure (Pr take ap)
open Measure.Seed.Support (Env)
open Q5Bounds.Frontend.SetProof.Order (closed)
open SetArithmetic (rename two three)
open GraphKit (depth)
open Force (Pf T Site tr Bundle pad named)
open Atoms.EqLogic (eqAt)
open private Force.trRename from Q5Bounds.Q5.Lower.Frontend.CodeSetForceProof
open private closedAt from Q5Bounds.Q5.Lower.Frontend.CodeSiteMeasureTestReflect

variable {n : Nat} {Γ : List (HF.Formula n)}
  {w : Site n} {q x y a b t z : Fin n}

namespace PairMatch
private def tests : List (HF.Formula 6) :=
  [closed 6 Order.eqRefl, closed 6 Order.eqSymm, closed 6 Order.eqTrans, closed 6 Order.eqMem,
    VonNeumannArithmetic.ordered 0 1 4,VonNeumannArithmetic.ordered 2 3 5,.eq 4 5]

private theorem small : ∀ P ∈ tests, depth P ≤ 2^220 := by
  simp only [tests,List.forall_mem_cons,List.not_mem_nil,IsEmpty.forall_iff,implies_true,and_true]
  decide +kernel

private theorem agree (E : Env tests) :
    Order.AtRank.Agree Measure.R tests (three 0 1 4) (three 0 1 5) 5 := by
  have u := Measure.pad (Env.refl E 0) (by decide : 2 ≤ 5)
  have v := Measure.pad (Env.refl E 1) (by decide : 2 ≤ 5)
  have h : Pr tests (.eq 4 5) 0 := take (List.get_mem tests (6 : Fin 7))
  exact Fin.cases ⟨u,u⟩ (Fin.cases ⟨v,v⟩ (fun _ => ⟨Measure.pad h (by decide),Env.symm E h⟩))

private theorem decode : Pr tests (.eq 0 2) 900 ∧ Pr tests (.eq 1 3) 900 := by
  have E : Env tests :=
    ⟨List.get_mem tests (0 : Fin 7),List.get_mem tests (1 : Fin 7),
     List.get_mem tests (2 : Fin 7),List.get_mem tests (3 : Fin 7)⟩
  have changePair : Pr tests (.imp (VonNeumannArithmetic.ordered 0 1 4) (VonNeumannArithmetic.ordered 0 1 5)) 297 :=
    Order.AtRank.congr E (VonNeumannArithmetic.ordered (0 : Fin 3) 1 2) (by decide +kernel)
      (three 0 1 4) (three 0 1 5) (agree E) (by decide)
  have h := ap changePair (take (d:=0) (List.get_mem tests (4 : Fin 7)))
  obtain ⟨l,r⟩ := Env.injective (x:=0) (y:=1) (u:=2) (v:=3) (w:=5)
    (Env.push E (VonNeumannArithmetic.ordered 0 1 5)) List.mem_cons_self (.tail _ (List.get_mem tests (5 : Fin 7)))
  exact ⟨Measure.pad (l.inlineProof h) (by decide),Measure.pad (r.inlineProof h) (by decide)⟩

private theorem atom {k : Nat} (σ : Fin k → Fin n) (i j : Fin k) :
    tr w q σ (.eq i j) = eqAt w q (σ i) (σ j) := rfl

end PairMatch

attribute [local irreducible] Force.tr eqAt
open PairMatch

theorem matchPair (A : Foundation.Data Γ w) (v : Pf Γ (Force.valid w q) 512)
    (nx : Pf Γ (named w x) T) (ny : Pf Γ (named w y) T)
    (na : Pf Γ (named w a) T) (nb : Pf Γ (named w b) T)
    (nt : Pf Γ (named w t) T) (nz : Pf Γ (named w z) T)
    (left : Pf Γ (tr w q (three x y t) (VonNeumannArithmetic.ordered 0 1 2)) (15*T))
    (right : Pf Γ (tr w q (three a b z) (VonNeumannArithmetic.ordered 0 1 2)) (15*T))
    (same : Pf Γ (eqAt w q t z) (15*T)) :
    Pf Γ (eqAt w q x a) (45*T) ∧ Pf Γ (eqAt w q y b) (45*T) := by
  let σ : Fin 6 → Fin n := Fin.cases x (Fin.cases y (Fin.cases a (three b t z)))
  have vp := pad v (show 512 ≤ T by decide)
  have env : Bundle.Ready Γ w q σ PairMatch.tests (15*T) := by
    refine ⟨⟨fun P m => ?_⟩,vp,Fin.cases nx (Fin.cases ny (Fin.cases na
      (Fin.cases nb (Fin.cases nt (fun _ => nz)))))⟩
    simp only [PairMatch.tests,List.mem_cons,List.not_mem_nil,or_false] at m
    rcases m with rfl|rfl|rfl|rfl|rfl|rfl|rfl
    · exact pad (closedAt (ForcedUnique.refl A vp)) (by decide)
    · exact pad (closedAt (ForcedUnique.symm A q)) (by decide)
    · exact pad (closedAt (ForcedUnique.trans A q)) (by decide)
    · exact pad (closedAt (ForcedUnique.mem A q)) (by decide)
    · rw [show VonNeumannArithmetic.ordered (0 : Fin 6) 1 4 = rename (three 0 1 4) (VonNeumannArithmetic.ordered 0 1 2)
        from rfl,Force.trRename,SetArithmetic.three_map]
      exact left
    · rw [show VonNeumannArithmetic.ordered (2 : Fin 6) 3 5 = rename (three 2 3 5) (VonNeumannArithmetic.ordered 0 1 2)
        from rfl,Force.trRename,SetArithmetic.three_map]
      exact right
    · rw [PairMatch.atom]
      exact same
  have l := env.force PairMatch.decode.1 le_rfl PairMatch.small A.order (by decide)
  have r := env.force PairMatch.decode.2 le_rfl PairMatch.small A.order (by decide)
  rw [PairMatch.atom] at l r
  exact ⟨pad l (by decide),pad r (by decide)⟩

end Q5Bounds.Frontend.SetProof.Search.Reflection.Operation.Forward.Joint.Lookup.Listing.SeedTests
end
