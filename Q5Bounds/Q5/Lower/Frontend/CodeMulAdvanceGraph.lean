import Q5Bounds.Q5.Lower.Frontend.CodeMulAdvanceStep

/-! # Updating the product iteration

The same graph update used for addition keeps the two witnesses of
emptiness. Its entry at the empty key is preserved by Keep.initial.
-/
noncomputable section
namespace Q5Bounds.Frontend.SetProof.MulAdvance
open Q5Bounds.Q5.Lower
open LaverWA0 VonNeumannArithmetic
open CodeInduction CodeInduction.ForcedFinish
open SetArithmetic (rename)
open GraphKit (depth depth_rename depth_and depth_ex)
open GroundMatrix.Terms.Addition (cap Fact)
open GroundMatrix.Terms.Multiplication (advanceF)
open AddAdvance (Basis Keep successorTest isSuccNumber choose graphDepth succDepth numDepth emptyDepth)
variable {n d e : Nat} {Γ : List (HF.Formula n)} {x y z u v w : Fin n} {p q : HF.Formula n}
open AddSeed
variable {a b c g h i j t : Fin n} {r : HF.Formula n}

open AddAdvance (graph)
variable {o : Fin n}

def state (g x y c o b : Fin n) := andF (empty o) (andF (empty b)
  (andF (entry g o b) (andF (entry g y c) (andF (functional g) (steps g x y)))))

def record (x y c : Fin n) := state 2 (liftSlot x) (liftSlot y) (liftSlot c) 1 0
def run (x y c : Fin n) := ex (ex (ex (record x y c)))

theorem stateDepth (g x y c o b : Fin n) : depth (state g x y c o b) = 111 := by
  simp only [state,depth_and,emptyDepth,entryDepth,functionalDepth,stepsDepth]
  rfl

theorem recordDepth (x y c : Fin n) : depth (record x y c) ≤ 128 :=
  (stateDepth ..).le.trans (by decide)

theorem runDepth (x y c : Fin n) : depth (run x y c) = 120 := by
  simp only [run,record,depth_ex,stateDepth]

private theorem publish (u : Pf Γ (state h x v w o b) 1348) : Pf Γ (run x v w) 1384 := by
  refine packThree (u:=record x v w) (d:=1348) h o b (recordDepth ..) ?_
  change Pf Γ (state h x v w o b) 1348
  exact u

private theorem replaceGraph (p : AddAdvance.Parts Γ g h y v w)
    (s : Pf Γ (successor y v) 256) (t : Pf Γ (graph c x w) 256)
    (u : Pf Γ (state g x y c o b) 0) : Pf Γ (run x v w) 1384 := by
  have room : price (state g x y c o b) ≤ K := by rw [price,stateDepth]; decide
  have z := u.left room
  have m := u.right room
  have e := m.left (by simp only [price,depth_and,emptyDepth,entryDepth,functionalDepth,stepsDepth]; decide)
  have r := m.right (by simp only [price,depth_and,emptyDepth,entryDepth,functionalDepth,stepsDepth]; decide)
  have i := r.left (by simp only [price,depth_and,entryDepth,functionalDepth,stepsDepth]; decide)
  have j := r.right (by simp only [price,depth_and,entryDepth,functionalDepth,stepsDepth]; decide)
  have l := j.left (by simp only [price,depth_and,entryDepth,functionalDepth,stepsDepth]; decide)
  have f := j.right (by simp only [price,depth_and,entryDepth,functionalDepth,stepsDepth]; decide)
  have old := f.right (by rw [price,depth_and,functionalDepth,stepsDepth]; decide)
  have first := p.keep.initial z (pad i (by decide))
  have all := extend p.keep s t old (pad l (by decide)) (pad p.last (by decide))
  have a := p.func.andI all (by rw [price,depth_and,functionalDepth,stepsDepth]; decide)
  have b' := p.last.andI a (by simp only [price,depth_and,entryDepth,functionalDepth,stepsDepth]; decide)
  have c' := first.andI b' (by simp only [price,depth_and,entryDepth,functionalDepth,stepsDepth]; decide)
  have d := e.andI c' (by simp only [price,depth_and,emptyDepth,entryDepth,functionalDepth,stepsDepth]; decide)
  exact publish (o:=o) (b:=b) (h:=h) (z.andI d
    (by change price (state h x v w o b) ≤ K; rw [price,stateDepth]; decide))

private theorem atState (k : Basis Γ) (s : Pf Γ (successor y v) 256)
    (t : Pf Γ (graph c x w) 256) (u : Pf Γ (state g x y c o b) 0) :
    Pf Γ (run x v w) 1432 := by
  have a := u.right (show price (state g x y c o b) ≤ K by rw [price,stateDepth]; decide)
  have d := a.right (by simp only [price,depth_and,emptyDepth,entryDepth,functionalDepth,stepsDepth]; decide)
  have e := d.right (by simp only [price,depth_and,entryDepth,functionalDepth,stepsDepth]; decide)
  have f := e.right (by simp only [price,depth_and,entryDepth,functionalDepth,stepsDepth]; decide)
  have funG := f.left (by rw [price,depth_and,functionalDepth,stepsDepth]; decide)
  let p := AddAdvance.patched g.succ v.succ w.succ 0
  have fresh : Pf (p :: Γ.map (rename Fin.succ)) p 0 := get List.mem_cons_self
  have sy : Pf (p :: Γ.map (rename Fin.succ)) (successor y.succ v.succ) 256 :=
    AddSeed.raise p s
  have next := replaceGraph (x:=x.succ) (c:=c.succ) (o:=o.succ) (b:=b.succ)
    ((k.next p).parts sy fresh) sy (AddSeed.raise p t) (AddSeed.raise p u)
  exact Deriv.exE (p:=p) (q:=run x v w) (k.make funG v w) next
    (by rw [price,depth_ex]; unfold p; rw [AddAdvance.patchedDepth]; decide)
    (by rw [price,runDepth]; decide)

open private Line.rename_comp from Q5Bounds.Q5.Lower.Frontend.CodeLineTheory

set_option maxHeartbeats 260000 in
theorem update (k : Basis Γ) (s : Pf Γ (successor y v) 256)
    (t : Pf Γ (graph c x w) 256) (u : Pf Γ (run x y c) 72) : Pf Γ (run x v w) 1576 := by
  let r := record x y c
  have e := ((k.next (ex (ex r))).next (ex r)).next r
  have d := atState (x:=liftSlot x) (y:=liftSlot y) (c:=liftSlot c)
    (v:=liftSlot v) (w:=liftSlot w) (g:=2) (o:=1) (b:=0) e
    (carry s r) (carry t r) (witness Γ r)
  have result : Pf (scope Γ r) (up (run x v w)) 1432 := by
    unfold up
    rw [Line.rename_comp,Line.rename_comp]
    exact d
  exact openThree (p:=run x v w) (u:=r) (e:=1432) u result (recordDepth ..)
    ((runDepth ..).le.trans (by decide))

end Q5Bounds.Frontend.SetProof.MulAdvance
end
