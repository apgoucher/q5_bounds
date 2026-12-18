import Q5Bounds.Q5.Lower.Frontend.CodePatchCompare

/-! # Functionality, insertion and retention for the selected set -/
noncomputable section
namespace Q5Bounds.Frontend.SetProof.Patch
open Q5Bounds.Q5.Lower
open LaverWA0 VonNeumannArithmetic
open CodeInduction CodeInduction.ForcedFinish
open SetArithmetic (rename)
open GraphKit (depth depth_rename depth_and depth_ex)
open GroundMatrix.Terms.Addition (cap Fact advanceF)
variable {n d e : Nat} {Γ : List (HF.Formula n)} {x y z u v w : Fin n}
open AddSeed
variable {a b c g h i j t p q r s A C S : Fin n}
open AddAdvance (neg patch patchF patched retain)

private theorem State.values (k : State Γ g v w p A h)
    (l : Pf Γ (entry h i a) 0) (r : Pf Γ (entry h i b) 0) :
    Pf Γ (.eq a b) 555 := by
  let u := row i.succ a.succ 0 h.succ
  let z := row i.succ.succ b.succ.succ 0 h.succ.succ
  let Δ := u :: Γ.map (rename Fin.succ)
  let Θ := z :: Δ.map (rename Fin.succ)
  have left : Pf Θ (row i.succ.succ a.succ.succ 1 h.succ.succ) 0 :=
    AddSeed.raise z (get (Γ:=Δ) (p:=u) (d:=0) List.mem_cons_self)
  have right : Pf Θ z 0 := get List.mem_cons_self
  have c := ((k.next u).next z).compareRows left right
  have j : Pf Δ (ex z) 0 := AddSeed.raise u r
  have d := Deriv.exE (p:=z) (q:=.eq a.succ b.succ) j c
    (by rw [price,depth_ex]; unfold z; rw [rowDepth]; decide) (of_decide_eq_true rfl)
  exact Deriv.exE (p:=u) (q:=.eq a b) l d
    (by rw [price,depth_ex]; unfold u; rw [rowDepth]; decide) (of_decide_eq_true rfl)

theorem State.functional (k : State Γ g v w p A h) : Pf Γ (functional h) 571 := by
  let l := entry h.succ.succ.succ 2 1
  let r := entry h.succ.succ.succ 2 0
  have u := ((k.fresh.fresh.fresh.push l).push r).values (i:=2) (a:=1) (b:=0)
    (get (.tail _ List.mem_cons_self)) (get List.mem_cons_self)
  apply u.impI.impI.allI.allI.allI.enlarge _ le_rfl
  simp only [price,l,r,depth,entryDepth,K,cap]
  exact of_decide_eq_true rfl

theorem State.finish (k : State Γ g v w p A h) : Pf Γ (patched g v w h) 595 := by
  have u := k.newEntry.andI k.retained
    (by rw [price,depth_and,entryDepth,AddAdvance.retainDepth]; decide)
  exact k.functional.andI u
    (by change price (patched g v w h) ≤ K; rw [price,AddAdvance.patchedDepth]; decide)

end Q5Bounds.Frontend.SetProof.Patch
end
