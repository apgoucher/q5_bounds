import Q5Bounds.Q5.Lower.Frontend.CodeSetActiveTag

/-! # Active membership is preserved when the condition is strengthened

The empty tag works unchanged. For a singleton tag the old condition
is retained as a witness. Only the edge to it needs to be extended.
-/
noncomputable section
namespace Q5Bounds.Frontend.SetProof.Force
open Q5Bounds.Q5.Lower LaverWA0 VonNeumannArithmetic
open CodeInduction Q5Bounds.Choice.SetForcing
open SetArithmetic (rename)
open GraphKit (depth depth_and depth_ex)
open private Prepare.MapProof Prepare.closeOne from Q5Bounds.Q5.Lower.Frontend.CodeSetPrepareBlock

variable {n d : Nat} {Γ : List (HF.Formula n)} {w : Site n} {q r x y : Fin n}

private theorem tagPrice (q x y c d : Fin n) :
    price (Certificate.activeF q x y c d) + 64 ≤ K := by
  have h : depth (Certificate.activeF q x y c d) ≤ 1000 := of_decide_eq_true rfl
  unfold price K
  omega

private theorem tagChange (o : Preorder Γ w) (v : Pf Γ (valid w r) 512)
    (link : Pf Γ (edge w r q) (2^239)) (x y : Fin n) :
    Prepare.MapProof Γ (Certificate.activeF q x y w.carrier w.order)
      (Certificate.activeF r x y w.carrier w.order) K (2^239+330) := by
  have i : extend Fin.succ Γ (Γ.map (rename Fin.succ)) := fun _ h => List.mem_map_of_mem h
  have j : extend Fin.succ (Γ.map (rename Fin.succ))
      ((Γ.map (rename Fin.succ)).map (rename Fin.succ)) := fun _ h => List.mem_map_of_mem h
  have h := Tag.changeTag (o.map (comp i j)) (carryValid (comp i j) v)
    (carryEdge (comp i j) link) 0
  exact Prepare.closeOne (Tag.underAnd (entry y.succ x.succ 0)
    (Tag.underOr (empty 0) (Prepare.closeOne (Tag.underAnd (doubleton 0 0 1) h))))

theorem active_down (o : Preorder Γ w) (_vq : Pf Γ (valid w q) 512)
    (vr : Pf Γ (valid w r) 512) (link : Pf Γ (edge w r q) (2^239))
    (a : Pf Γ (Certificate.activeF q x y w.carrier w.order) 512) :
    Pf Γ (Certificate.activeF r x y w.carrier w.order) (2^240) := by
  have b := tagChange o vr link x y (tagPrice ..) (tagPrice ..)
  have l := tagPrice q x y w.carrier w.order
  have h := tagPrice r x y w.carrier w.order
  apply (a.cut b).enlarge _ (by decide)
  rw [price,depth]
  unfold price at l h
  omega

end Q5Bounds.Frontend.SetProof.Force
end
