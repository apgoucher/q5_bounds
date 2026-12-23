import Q5Bounds.Q5.Lower.Frontend.ForcingSignedBranch

/-! # The two remaining move arities of the signed graph -/
noncomputable section
namespace Q5Bounds.Frontend.SetProof.Measure.Pinned.Signed
open Q5Bounds.Q5.Lower
open LaverWA0 VonNeumannArithmetic
open CodeInduction CodeInduction.ForcedFinish
open GraphKit (depth depth_rename depth_and depth_ex)
open Force (Pf K get ap pad carry T Site valid named tr edge)
open SetArithmetic (rename two three)
open Q5Bounds.Choice.Relativize (rel)
variable {n m d k h r : Nat} {Γ : List (HF.Formula n)} {Δ : List (HF.Formula m)}
    {u v a b : HF.Formula n} {E : Site n} {U p X Y : Fin n}

open GraphKit (Clause NameTests)
open Source.Forcing.Realize (tests)
open Q5Bounds.DoughertyJech.Embeddings.Relations (resultF Basic subF)
open private Line.rename_comp Line.rename_and Line.rename_ex
  from Q5Bounds.Q5.Lower.Frontend.CodeLineTheory
variable {e x y z w x' y' z' w' H H' V : Fin n}

open private Clause.keep Clause.slot Clause.moveLaw Clause.block Clause.each
  from Q5Bounds.Q5.Lower.GraphClauses
open private capacity from Q5Bounds.Q5.Lower.Frontend.ForcingMeasureRegistryTwo

private def links3 (e x y z x' y' z' : Fin n) :=
  andF (entry e x x') (andF (entry e y y') (andF (entry e z z') emptyTail))

private def links4 (e x y z w x' y' z' w' : Fin n) :=
  andF (entry e x x') (links3 e y z w y' z' w')

private def tri (P : HF.Formula 3) (x y z : Fin n) :=
  rename (three x y z) P

private theorem renTri (P : HF.Formula 3) (f : Fin n → Fin m) (x y z : Fin n) :
    rename f (tri P x y z) = tri P (f x) (f y) (f z) := by
  rw [tri,tri,Line.rename_comp,SetArithmetic.three_map]

private theorem threeExact (P : HF.Formula 3) :
    Clause.law (.move P) =
      .all (.all (.all (.all (.all (.all (.imp (links3 6 3 4 5 0 1 2)
        (Superhuge.both (tri P 3 4 5) (tri P 0 1 2)))))))) := by
  have a : Clause.keep (k:=4) 3 ∘ Clause.slot (k:=1) 3 =
      three (3 : Fin 7) 4 5 := funext (Fin.cases rfl
        (Fin.cases rfl (Fin.cases rfl fun i => i.elim0)))
  have b : Clause.slot (k:=4) 3 = three (0 : Fin 7) 1 2 := funext (Fin.cases rfl
    (Fin.cases rfl (Fin.cases rfl fun i => i.elim0)))
  simp only [Clause.law,Clause.moveLaw,Clause.block,Clause.each,a,b]
  rfl

private theorem fourExact (P : HF.Formula 4) :
    Clause.law (.move P) =
      .all (.all (.all (.all (.all (.all (.all (.all
        (.imp (links4 8 4 5 6 7 0 1 2 3)
          (Superhuge.both (payload P 4 5 6 7) (payload P 0 1 2 3)))))))))) := by
  have a : Clause.keep (k:=5) 4 ∘ Clause.slot (k:=1) 4 =
      NameTests.four (4 : Fin 9) 5 6 7 := funext (Fin.cases rfl
        (Fin.cases rfl (Fin.cases rfl (Fin.cases rfl fun i => i.elim0))))
  have b : Clause.slot (k:=5) 4 = NameTests.four (0 : Fin 9) 1 2 3 := funext (Fin.cases rfl
        (Fin.cases rfl (Fin.cases rfl (Fin.cases rfl fun i => i.elim0))))
  simp only [Clause.law,Clause.moveLaw,Clause.block,Clause.each,a,b]
  rfl

private theorem entryDepth (e x y : Fin n) : depth (entry e x y) = 24 := rfl

private theorem join3 (l : Pf Γ (entry e x x') h) (j : Pf Γ (entry e y y') h)
    (k : Pf Γ (entry e z z') h) (pay : 2 ≤ h) :
    Pf Γ (links3 e x y z x' y' z') (h+72) := by
  have a := k.andI (emptyProof Γ) (by simp only [price,K,depth_and,entryDepth,emptyTail,depth]; decide)
  have b := j.andI a (by simp only [price,K,depth_and,entryDepth,emptyTail,depth]; decide)
  exact Force.pad (l.andI b (by simp only [price,K,depth_and,entryDepth,emptyTail,depth]; decide)) (by omega)

private theorem sendTri {P : HF.Formula 3} (g : Registry Γ e)
    (u : Clause.move P ∈ tests.clauses) (s : depth P ≤ 470) (pay : 568 ≤ h)
    (l : Pf Γ (entry e x x') h) (j : Pf Γ (entry e y y') h)
    (k : Pf Γ (entry e z z') h) (p : Pf Γ (tri P x y z) h) :
    Pf Γ (tri P x' y' z') (h+98) := by
  have a := g.read _ u
  rw [registered,threeExact] at a
  have b : depth (Clause.law (.move P)) ≤ 525 :=
    (Clause.depth_law _).trans (Nat.add_le_add_right (Nat.add_le_add_right s (5*3)) 40)
  rw [threeExact] at b
  have t := a.specialise z (capacity (b.trans (by decide)))
  have t := t.specialise y (capacity (by simp only [depth] at b ⊢; omega))
  have t := t.specialise x (capacity (by simp only [depth] at b ⊢; omega))
  have t := t.specialise z' (capacity (by simp only [depth] at b ⊢; omega))
  have t := t.specialise y' (capacity (by simp only [depth] at b ⊢; omega))
  have t := t.specialise x' (capacity (by simp only [depth] at b ⊢; omega))
  simp only [Superhuge.both,Line.rename_and,rename,renTri] at t
  have f : Pf Γ ((links3 e x y z x' y' z').imp
      (Superhuge.both (tri P x y z) (tri P x' y' z'))) 564 := t
  have r := Force.ap f (join3 l j k (by omega))
  have c := r.left (capacity (by simp only [depth_and,depth,tri,depth_rename]; omega))
  exact Force.pad (Force.ap c p) (by omega)

theorem sendThree (g : Registry Γ e) (pay : 568 ≤ h)
    (l : Pf Γ (entry e x x') h) (j : Pf Γ (entry e y y') h)
    (k : Pf Γ (entry e z z') h) (p : Pf Γ (ordered x y z) h) :
    Pf Γ (ordered x' y' z') (h+98) := by
  have u : Clause.move (ordered 0 1 2 : HF.Formula 3) ∈ tests.additional :=
    .tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ List.mem_cons_self)))))
  exact sendTri g (List.mem_append_right _ u) (by decide) pay l j k p

theorem sendFour {P : HF.Formula 4} (g : Registry Γ e)
    (u : Clause.move P ∈ tests.clauses) (s : depth P ≤ 470) (pay : 568 ≤ h)
    (l : Pf Γ (entry e x x') h) (j : Pf Γ (entry e y y') h)
    (k : Pf Γ (entry e z z') h) (m : Pf Γ (entry e w w') h)
    (p : Pf Γ (payload P x y z w) h) : Pf Γ (payload P x' y' z' w') (h+122) := by
  have a := g.read _ u
  rw [registered,fourExact] at a
  have b : depth (Clause.law (.move P)) ≤ 530 :=
    (Clause.depth_law _).trans (Nat.add_le_add_right (Nat.add_le_add_right s (5*4)) 40)
  rw [fourExact] at b
  have t := a.specialise w (capacity (b.trans (by decide)))
  have t := t.specialise z (capacity (by simp only [depth] at b ⊢; omega))
  have t := t.specialise y (capacity (by simp only [depth] at b ⊢; omega))
  have t := t.specialise x (capacity (by simp only [depth] at b ⊢; omega))
  have t := t.specialise w' (capacity (by simp only [depth] at b ⊢; omega))
  have t := t.specialise z' (capacity (by simp only [depth] at b ⊢; omega))
  have t := t.specialise y' (capacity (by simp only [depth] at b ⊢; omega))
  have t := t.specialise x' (capacity (by simp only [depth] at b ⊢; omega))
  simp only [Superhuge.both,Line.rename_and,rename,renPayload] at t
  have f : Pf Γ ((links4 e x y z w x' y' z' w').imp
      (Superhuge.both (payload P x y z w) (payload P x' y' z' w'))) 568 := t
  have r := Force.ap f (l.andI (join3 j k m (by omega)) (by simp only [price,K,links3,depth_and,entryDepth,emptyTail,depth]; decide))
  have c := r.left (capacity (by simp only [depth_and,depth,payload,depth_rename]; omega))
  exact Force.pad (Force.ap c p) (by omega)

end Q5Bounds.Frontend.SetProof.Measure.Pinned.Signed
end
