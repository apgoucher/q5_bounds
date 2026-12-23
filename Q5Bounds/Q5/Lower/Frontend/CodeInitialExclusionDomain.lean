import Q5Bounds.Q5.Lower.Frontend.CodeInitialExclusion

/-! # Domain membership for the two objects of a local failure

Along the edge W → R, downward closure gives an image of the low
bounding set T. Apply the same closure law at that edge out of T,
then use the domain law to put either member of T in R. No separate
transitivity certificate or registration is needed.
-/
noncomputable section
namespace Q5Bounds.Frontend.SetProof.GraphCollect.Assemble.Gap.Early.Index.DC.Exclusion
open Q5Bounds.Q5 Q5Bounds.Q5.Lower
open LaverWA0 VonNeumannArithmetic
open CodeInduction
open GraphKit
open Force (Pf ap pad carry)
open Measure.Pinned (image)
variable {n d e : Nat} {Γ : List (HF.Formula n)}
  {E W R L Y κ l p t η r x C D T u v : Fin n}

theorem childImage (c : Initial.Context Γ E W R L Y κ l)
    (h : Pf Γ (entry E u v) 0) (a : Pf Γ (.mem x u) d) :
    Pf Γ (image E x) (max 7 d + 1) := by
  have b := c.down
  rw [Premise.atIndex,Premise.downward] at b
  have i := b.specialise u (of_decide_eq_true rfl)
  have j := i.specialise v (of_decide_eq_true rfl)
  have z : Pf Γ ((entry E u v).imp (.all (.imp (.mem 0 u.succ) (image E.succ 0)))) 4 := j
  have q : Pf Γ ((HF.Formula.mem x u).imp (image E x)) 7 :=
    ((ap z h).allE x).enlarge (of_decide_eq_true rfl) le_rfl
  exact ap q a

theorem memberDomain (c : Initial.Context Γ E W R L Y κ l)
    (low : Pf Γ (.mem T W) d) (a : Pf Γ (.mem x T) e) :
    Pf Γ (.mem x R) (max (max 7 d + 1) (max 7 e + 2) + 48) := by
  obtain ⟨_,_,_,wt,_⟩ := c.part.stairs
  refine openImage (childImage c wt low) (of_decide_eq_true rfl) ?_
  intro m Δ f h v edge
  have b := c.map h
  have hit := childImage b edge (x:=f x) (carry h a)
  have q : Pf Δ ((image (f E) (f x)).imp (.mem (f x) (f R))) 2 :=
    (b.part.back.allE (f x)).enlarge (of_decide_eq_true rfl) le_rfl
  exact pad (ap q hit) (by omega)

theorem inDomain (c : Initial.Context Γ E W R L Y κ l)
    (z : LocalFailure Γ W κ p t η r x C D T) :
    Pf Γ (.mem r R) (2^238) ∧ Pf Γ (.mem x R) (2^238) :=
  ⟨pad (memberDomain c z.low z.rule) (by decide),pad (memberDomain c z.low z.range) (by decide)⟩

end Q5Bounds.Frontend.SetProof.GraphCollect.Assemble.Gap.Early.Index.DC.Exclusion
end
