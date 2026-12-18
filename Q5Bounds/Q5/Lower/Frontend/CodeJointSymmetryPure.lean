import Q5Bounds.Q5.Lower.Frontend.CodeJointSymmetryKit
import Q5Bounds.Q5.Lower.Frontend.CodeComposeLogic
import Q5Bounds.Q5.Lower.Frontend.CodePreparedBlock

/-! # A single pure set sentence for two actions at one refinement

F acts on conditions and H on arbitrary entries of the upper level.
The fixedness assertion covers the entire smaller level, so none
of the five parameters in the translation occurs in this sentence. -/
noncomputable section
namespace Q5Bounds.Frontend.SetProof.Search.Reflection.Operation.Forward.Joint.Symmetry.Image
open Q5Bounds.Q5.Lower
open LaverWA0 VonNeumannArithmetic
open CodeInduction
open Force Decide
open GraphKit (depth_rename depth_ex)
open GraphKit (depth)
open SetArithmetic (rename)
variable {n m r : Nat} {Γ : List (HF.Formula n)} {Δ : List (HF.Formula m)}
    {f : Fin n → Fin m} {w : Site n} {p q x y a b t u J B M g G F H : Fin n}
    {σ τ : Fin r → Fin n}
variable {d e : Nat} {X P : HF.Formula n}
open Order.Compose (Hit)
variable {L D z : Fin n}

def pairsOn (M J : Fin n) : HF.Formula n :=
  andF (.all ((HF.Formula.mem 0 M.succ).imp (ex (entry J.succ.succ 1 0))))
    (.all (.all ((entry J.succ.succ 1 0).imp
      (andF (.mem 1 M.succ.succ) (andF (.mem 0 M.succ.succ) (entry J.succ.succ 0 1))))))

def preserves (M J D : Fin n) : HF.Formula n :=
  andF (.all ((HF.Formula.mem 0 D.succ).imp (.mem 0 M.succ)))
    (.all (.all ((entry J.succ.succ 1 0).imp
      ((HF.Formula.mem 1 D.succ.succ).imp (.mem 0 D.succ.succ)))))

def fixes (H L : Fin n) : HF.Formula n :=
  .all ((HF.Formula.mem 0 L.succ).imp (entry H.succ 0 0))

def preservesOrder (w : Site n) (F : Fin n) : HF.Formula n :=
  let F' := Prepared.shiftSlots n 4 F
  let W := (w.map (Prepared.shiftSlots n 4))
  .all (.all (.all (.all ((entry F' 3 2).imp
      ((entry F' 1 0).imp
      ((Force.valid W 3).imp
      ((Force.valid W 2).imp
      ((edge W 3 1).imp
      (edge W 2 0)))))))))

def preservesActive (w : Site n) (F H : Fin n) : HF.Formula n :=
  let F' := Prepared.shiftSlots n 6 F
  let H' := Prepared.shiftSlots n 6 H
  let W := (w.map (Prepared.shiftSlots n 6))
  .all (.all (.all (.all (.all (.all ((entry F' 5 4).imp
      ((entry H' 3 2).imp
      ((entry H' 1 0).imp
      ((Force.valid W 5).imp
      ((Force.valid W 4).imp
      ((Atoms.EqLogic.active W 5 3 1).imp
      (Atoms.EqLogic.active W 4 2 0))))))))))))

def rules (w : Site n) (M F H : Fin n) : HF.Formula n :=
  andF (pairsOn M F) (andF (pairsOn M H)
    (andF (preserves M F w.carrier) (andF (preserves M H w.names)
      (andF (preservesOrder w F) (preservesActive w F H)))))

def jointFacts (w : Site n) (M L p t F H q z : Fin n) : HF.Formula n :=
  andF (entry F p q) (andF (Force.valid w q) (andF (Force.valid w z)
    (andF (edge w z q) (andF (edge w z t)
      (andF (fixes H L) (rules w M F H))))))

def witnesses (w : Site n) (M L p t : Fin n) : HF.Formula n :=
  let v := Prepared.shiftSlots n 4
  Prepared.telescope n 4 (jointFacts (w.map v) (v M) (v L) (v p) (v t) 3 2 1 0)

private theorem ent (J x y : Fin n) : depth (entry J x y) = 24 := rfl

theorem factsSize (w : Site n) (M L p t F H q z : Fin n) :
    depth (jointFacts w M L p t F H q z) ≤ 430 := by
  let W := w.map (Prepared.shiftSlots n 6)
  have h := Atoms.EqLogic.activeDepth W 5 3 1
  have k := Atoms.EqLogic.activeDepth W 4 2 0
  unfold W at h k
  simp only [jointFacts,rules,pairsOn,preserves,preservesOrder,preservesActive,fixes,
    edge,Force.valid,GraphKit.depth_and,depth_ex,ent,depth]
  omega

theorem witnessesPrice (w : Site n) (M L p t : Fin n) :
    price (witnesses w M L p t) + 64 ≤ K := by
  let v := Prepared.shiftSlots n 4
  have h := factsSize (w.map v) (v M) (v L) (v p) (v t) 3 2 1 0
  unfold v at h
  simp only [witnesses,price,Prepared.telescopeDepth,K]
  omega

end Q5Bounds.Frontend.SetProof.Search.Reflection.Operation.Forward.Joint.Symmetry.Image
end
