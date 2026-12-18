import Q5Bounds.Q5.Lower.Frontend.CodeMulAdvanceGraph

/-! # Closed successor rule for multiplication

The fixed argument appears on the right of the sum in each product
update. The new product's number predicate comes directly from this sum.
The same two set laws used for the addition update are discharged here.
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

open AddAdvance (graph premises)
open private AddAdvance.basis AddAdvance.five from Q5Bounds.Q5.Lower.Frontend.CodeAddAdvance

def product (x y c : Fin n) :=
  andF (number x) (andF (number y) (andF (number c) (run x y c)))

theorem productDepth (x y c : Fin n) : depth (product x y c) = 129 := by
  simp only [product,depth_and,numDepth,runDepth]
  rfl

private theorem third (a : Pf Γ (graph c x w) 0) : Pf Γ (number w) 72 := by
  have l := a.right (show price (graph c x w) ≤ K by rw [price,graphDepth]; decide)
  have r := l.right (by simp only [price,depth_and,numDepth,AddAdvance.runDepth]; decide)
  exact r.left (by rw [price,depth_and,numDepth,AddAdvance.runDepth]; decide)

theorem nextProduct (k : Basis Γ) (a : Pf Γ (product x y c) 0)
    (s : Pf Γ (successor y v) 24) (t : Pf Γ (graph c x w) 0) :
    Pf Γ (product x v w) 1648 := by
  have r : price (product x y c) ≤ K := by rw [price,productDepth]; decide
  have b := a.right r
  have z : price (andF (number y) (andF (number c) (run x y c))) ≤ K := by
    simp only [price,depth_and,numDepth,runDepth]
    decide
  have ny := isSuccNumber k.env (pad (b.left z) (by decide)) s
  have run₀ := (b.right z).right (by rw [price,depth_and,numDepth,runDepth]; decide)
  have run₁ := update k (pad s (by decide)) (pad t (by decide)) run₀
  have u := (third t).andI run₁ (by rw [price,depth_and,numDepth,runDepth]; decide)
  have j := ny.andI u (by simp only [price,depth_and,numDepth,runDepth]; decide)
  exact (a.left r).andI j (by change price (product x v w) ≤ K; rw [price,productDepth]; decide)

private theorem close {a b c d : HF.Formula 5} (u : Pf (c :: b :: a :: AddAdvance.five) d 1648)
    (ha : depth a ≤ 129) (hb : depth b ≤ 129) (hc : depth c ≤ 129) (hd : depth d ≤ 129) :
    Pf premises (.all (.all (.all (.all (.all (a.imp (b.imp (c.imp d)))))))) 1674 := by
  unfold AddAdvance.five at u
  apply u.impI.impI.impI.allI.allI.allI.allI.allI.enlarge _ le_rfl
  simp only [price,depth,K,cap]
  omega

set_option maxHeartbeats 320000 in
theorem pureAdvance : Pf premises advanceF 1674 := by
  let a := product (4 : Fin 5) 3 2
  let b := successor (3 : Fin 5) 1
  let c := graph (2 : Fin 5) 4 0
  have k : Basis (c :: b :: a :: AddAdvance.five) :=
    ((AddAdvance.basis.fresh.fresh.fresh.fresh.fresh.push a).push b).push c
  have u := nextProduct (x:=4) (y:=3) (c:=2) (v:=1) (w:=0) k
    (get (.tail _ (.tail _ List.mem_cons_self))) (get (.tail _ List.mem_cons_self))
    (get List.mem_cons_self)
  have t := close (a:=a) (b:=b) (c:=c) (d:=product 4 1 0) u (productDepth ..).le
    ((succDepth ..).le.trans (by decide)) ((graphDepth ..).le.trans (by decide)) (productDepth ..).le
  exact t

theorem priced : Fact start advanceF 18858 := by
  have s : Supply start Fin.elim0 premises cap 17184 := by
    refine ⟨fun i => i.elim0, ?_⟩
    intro p hp
    rcases List.mem_cons.mp hp with rfl | hp
    · exact AddAdvance.Cycle.asymmetry.enlarge (by decide) (by decide)
    rcases List.mem_cons.mp hp with rfl | hp
    · exact Patch.update Patch.separation
    exact (AddSeed.supply.facts p hp).enlarge le_rfl (by decide)
  exact pureAdvance.transport le_rfl s

theorem advance : Fact start advanceF cap := priced.enlarge le_rfl (by decide)

end Q5Bounds.Frontend.SetProof.MulAdvance
end
