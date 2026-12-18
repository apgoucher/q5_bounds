import Q5Bounds.Q5.Lower.Frontend.ForcingGraphTuple
import Q5Bounds.Q5.Lower.Frontend.ForcingGraphMoveLaw

/-! # Opening a stored row with an arbitrary ambient conclusion

An entry is opened only after the two guarded arguments are supplied.
All old arguments and already opened rows lift through the two
existential eliminations. -/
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

open GraphKit (Clause)
open GraphSetup (names)
variable {ι : VariableRenaming names F}

open private fwd from Q5Bounds.Q5.Lower.Frontend.CodeCoordOrder

theorem openJ (h : D Γ (law g a b) 50100)
    (hx : H Γ x 1000) (hy : H Γ y 1000) (m : D Γ (J b x y) 1000) :
    D Γ (stored g a x y) 52000 := by
  have f := specialise h (x:=x) (y:=y)
    (hx.enlarge le_rfl (by decide)) (hy.enlarge le_rfl (by decide))
  apply ((fwd f).mp m).enlarge _ (by decide)
  have j := rankJ b x y
  have t := rankStored g a x y
  simp only [formulaRank,K]; omega

theorem shiftAt (P : HF.Formula n) (σ : Fin n → Idx F)
    (ρ : VariableRenaming F G) :
    (ambient P (nm ∘ σ)).renameFree ρ = ambient P (nm ∘ ρ ∘ σ) := by
  refine Eq.trans (Formula.substituteMapped_of_renaming ρ _).symm ?_
  change inst (ambient P (nm ∘ σ)) (VariableSubstitution.of_renaming ρ) = _
  rw [Local.substAmbient]; rfl

theorem useTupleRow {x₀ y₀ : Idx F} {P : HF.Formula n} {σ τ : Fin n → Idx F}
    (size : depth P ≤ 580)
    (h : D Γ (stored g a x₀ y₀) d)
    (body : D (rowScope Γ g a x₀ y₀)
      ((ambient P (nm ∘ twice ∘ σ)).imp (ambient P (nm ∘ twice ∘ τ))) e) :
    D Γ ((ambient P (nm ∘ σ)).imp (ambient P (nm ∘ τ))) (max d e + 8) := by
  let Q := (ambient P (nm ∘ σ)).imp (ambient P (nm ∘ τ))
  have small : formulaRank Q ≤ 5000 := by
    have p := ambientCost P (nm ∘ σ)
    have q := ambientCost P (nm ∘ τ)
    unfold Q; rw [formulaRank]; omega
  let Δ := sourceBody g a x₀ y₀ :: liftHyps .raw Γ
  have m : Deduction Δ (sourceBody g a x₀ y₀) 0 0 := .hyp .here
  have inner : D Δ (Q.weakenFree Kind.raw) (e+4) := by
    have b : D (rowScope Γ g a x₀ y₀) ((Q.weakenFree Kind.raw).weakenFree Kind.raw) e := by
      simp only [Q,Compose.weaken,rImp,shiftAt]
      exact body
    apply (m.exE (b:=rowBody g a x₀ y₀) (q:=Q.weakenFree Kind.raw) b).enlarge _ (by omega)
    have r : formulaRank (rowBody g a x₀ y₀) ≤ 18 := rankRaw ..
    rw [formulaRank_weaken]; unfold K; omega
  apply (h.exE (b:=sourceBody g a x₀ y₀) (q:=Q) inner).enlarge _ (by omega)
  have r : formulaRank (sourceBody g a x₀ y₀) ≤ 18 := rankTarget ..
  unfold K; omega

structure Batch (Γ : Assumptions F) (ι : VariableRenaming names F) (a : Idx F)
    (x y : Fin n → Idx F) (k d : Nat) : Prop where
  left : ∀ i, H Γ (x i) (1000+d)
  right : ∀ i, H Γ (y i) (1000+d)
  waiting : ∀ i : Fin n, i.val < k → D Γ (stored (ι .here) a (x i) (y i)) (52000+d)
  seen : ∀ i : Fin n, k ≤ i.val → ∃ u v, D Γ (raw (ι .here) a (x i) (y i) u v) d

variable {xs ys : Fin n → Idx F}

theorem Batch.advance (r : Batch Γ ι a xs ys (k+1) d) (i : Fin n) (eq : i.val = k) :
    Batch (rowScope Γ (ι .here) a (xs i) (ys i))
      (fun j => twice (ι j)) (twice a) (twice ∘ xs) (twice ∘ ys) k (d+4) := by
  refine ⟨fun j => inRow (r.left j) _ _ _ _,fun j => inRow (r.right j) _ _ _ _,?_,?_⟩
  · intro j hj
    have p := inRow (r.waiting j (by omega)) (ι .here) a (xs i) (ys i)
    simp only [Compose.weaken,rStored] at p
    exact p
  · intro j hj
    by_cases h : j = i
    · subst j
      exact ⟨xSlot F,.here,(Deduction.hyp .here).enlarge (by decide) (by omega)⟩
    have ne : i.val ≠ j.val := fun e => h (Fin.ext e.symm)
    obtain ⟨u,v,p⟩ := r.seen j (by omega)
    have q := inRow p (ι .here) a (xs i) (ys i)
    simp only [Compose.weaken,rRaw] at q
    exact ⟨twice u,twice v,q⟩

end Q5Bounds.Frontend.SetProof.GraphCollect.Stored
end
