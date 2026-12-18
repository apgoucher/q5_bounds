import Q5Bounds.Q5.Lower.Frontend.ForcingGraphFunction
import Q5Bounds.Q5.Lower.Frontend.ForcingAmbientScope

/-! # Transporting a whole formula along equal representatives

A single substitution in the first-order frontend gives both directions
for all the coordinates together. This includes formulas with binders.
The positions are independent even if the actual names coincide. -/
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

open private Line.read_imp from Q5Bounds.Q5.Lower.Frontend.CodeLineTheory

private def liftEq (n : Nat) : Fin n → HF.Formula (n+n) :=
  fun i => .eq (Fin.castAdd n i) (Fin.natAdd n i)

private def glued (n : Nat) := List.ofFn (liftEq n) ++ theory (n+n)

private theorem glueEnv (n : Nat) : Order.EqEnv (glued n) := by
  have e := env (n+n)
  exact ⟨List.mem_append_right _ e.r, List.mem_append_right _ e.s,
    List.mem_append_right _ e.t, List.mem_append_right _ e.m⟩

private theorem glueProof (l : RawSeparate.Laws Γ e) (ed : e ≤ d) (σ τ : Fin n → Idx F)
    (hs : ∀ i, H Γ (σ i) d) (ht : ∀ i, H Γ (τ i) d)
    (p : ∀ i, D Γ (ep (σ i) (τ i)) d) :
    S Γ (Fin.append σ τ) (glued n) d := by
  have q : ∀ i, H Γ (Fin.append σ τ i) d := by
    intro i
    induction i using Fin.addCases with
    | left i => rw [Fin.append_left]; exact hs i
    | right i => rw [Fin.append_right]; exact ht i
  refine ⟨q,?_⟩
  intro r h
  rcases List.mem_append.mp h with h|h
  · obtain ⟨i,rfl⟩ := List.mem_ofFn.mp h
    rw [liftEq,readEq]
    rw [Fin.append_left,Fin.append_right]; exact p i
  exact (init l ed _ q).facts r h

theorem changeNames (l : RawSeparate.Laws Γ e) (ed : e ≤ d)
    (P : HF.Formula n) (size : depth P ≤ 580) (σ τ : Fin n → Idx F)
    (hs : ∀ i, H Γ (σ i) d) (ht : ∀ i, H Γ (τ i) d)
    (p : ∀ i, D Γ (ep (σ i) (τ i)) d) :
    D Γ ((ambient P (nm ∘ σ)).imp (ambient P (nm ∘ τ))) (d+7100) ∧
    D Γ ((ambient P (nm ∘ τ)).imp (ambient P (nm ∘ σ))) (d+7100) := by
  have s := glueProof l ed σ τ hs ht p
  have m : ∀ i : Fin n, Pf (glued n) (.eq (Fin.castAdd n i) (Fin.natAdd n i)) 0 :=
    fun i => Force.get (List.mem_append_left _ (List.mem_ofFn.mpr ⟨i,rfl⟩))
  have a := glueEnv n
  have h := a.substitute P (size.trans (by decide)) _ _ m
  have k := a.substitute P (size.trans (by decide)) _ _ (fun i => a.symm (m i))
  have fwd := (Force.pad h (show _ ≤ 7100 by omega)).transport le_rfl s
  have rev := (Force.pad k (show _ ≤ 7100 by omega)).transport le_rfl s
  have left : (nm ∘ Fin.append σ τ) ∘ Fin.castAdd n = nm ∘ σ := by
    funext i; simp only [Function.comp_apply,Fin.append_left]
  have right : (nm ∘ Fin.append σ τ) ∘ Fin.natAdd n = nm ∘ τ := by
    funext i; simp only [Function.comp_apply,Fin.append_right]
  rw [Line.read_imp, Line.read_rename, Line.read_rename, left, right,
      Line.read_ambient,Line.read_ambient] at fwd rev
  exact ⟨fwd,rev⟩

end Q5Bounds.Frontend.SetProof.GraphCollect.Stored
end
