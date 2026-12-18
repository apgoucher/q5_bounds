import Q5Bounds.Q5.Lower.Frontend.CodeGroundList
import Q5Bounds.Q5.Lower.Frontend.CodeComposeSyntax
import Q5Bounds.Q5.Lower.Frontend.CodeChainInduction

/-! # Induction for equality of names below a fixed level

Fix the site and the cutoff before induction. The second name and both
conditions are quantified inside the predicate, so that the induction
hypothesis can be applied after refining a condition. -/
noncomputable section
namespace Q5Bounds.Frontend.SetProof.Search.Reflection.Operation.Forward.Joint.Lookup.Listing.Transversal
open Q5Bounds.Q5.Lower
open LaverWA0 VonNeumannArithmetic
open CodeInduction CodeInduction.ForcedFinish
open SetArithmetic (rename three)
open GraphKit (depth depth_and depth_ex depth_rename)
open GraphKit.Orders (cutF dep_cut)
open Order.Compose (Hit Goal done small)
open Force (Pf Site valid get ap pad carry comp edge carryEdge carryValid)
open Atoms.EqLogic (eqAt memAt active carryEq carryActive)
variable {n m d : Nat} {Γ : List (HF.Formula n)} {Δ : List (HF.Formula m)}
    {B U W M δ K σ c J S : Fin n} {f : Fin n → Fin m} {w : Site n}
    {p h u v r i x y z X q t b : Fin n} {α : Fin 19 → Fin n} {Ω : List (HF.Formula 1)}

open Foundation.Chain (box)

namespace Descent

def matrix (w : Site n) (c J x y p q : Fin n) :=
  HF.Formula.imp (.mem x J) (.imp (.mem y J) (.imp (Force.valid w p) (.imp (Force.valid w q)
    (.imp (cutF p c q) (.imp (eqAt w p x y) (eqAt w q x y))))))

def claim (w : Site n) (c J x : Fin n) :=
  HF.Formula.all (.all (.all (matrix (((w.map Fin.succ).map Fin.succ).map Fin.succ)
    c.succ.succ.succ J.succ.succ.succ x.succ.succ.succ 2 1 0)))

def test (w : Site n) (c J : Fin n) := claim (w.map Fin.succ) c.succ J.succ 0

theorem matrixSize (w : Site n) (c J x y p q : Fin n) :
    depth (matrix w c J x y p q) ≤ 92 := by
  have u := Atoms.EqLogic.eqDepth w p x y
  have v := Atoms.EqLogic.eqDepth w q x y
  have k := dep_cut p c q
  simp only [matrix,Force.valid,depth]
  omega

theorem claimSize (w : Site n) (c J x : Fin n) : depth (claim w c J x) ≤ 95 := by
  have u := matrixSize (((w.map Fin.succ).map Fin.succ).map Fin.succ)
    c.succ.succ.succ J.succ.succ.succ x.succ.succ.succ 2 1 0
  simp only [claim,depth]
  omega

theorem testSize (w : Site n) (c J : Fin n) : depth (test w c J) ≤ 95 :=
  claimSize ..

theorem boxSize (w : Site n) (c J : Fin n) : depth (box (box (test w c J))) ≤ 2^251 := by
  have k := testSize w c J
  have u := Foundation.Chain.boxDepth (test w c J)
  have v := Foundation.Chain.boxDepth (box (test w c J))
  omega

end Descent

def descentRule : GroundRules.Rule :=
  GroundRules.Rule.induct (box (box (Descent.test (n:=5) ⟨0,1,2⟩ 3 4)))
    (by decide) (Descent.boxSize ..)

end Q5Bounds.Frontend.SetProof.Search.Reflection.Operation.Forward.Joint.Lookup.Listing.Transversal
end
