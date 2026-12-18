import Q5Bounds.Q5.Lower.Frontend.CodeRowLogicVacDelete

/-! # The second separation in a vacuity countertable -/
noncomputable section
namespace Q5Bounds.Frontend.SetProof.Row.Rejection.Probe.Logic.Vac
open Q5Bounds.Q5.Lower
open LaverWA0 VonNeumannArithmetic
open CodeInduction
open Source.Forcing.Arithmetic.Test (pairF numeralF)
open MatrixEval.RejectPath (Pattern)
open MP.Witness.Reach (Base)
open Strong (Pf pad fit get extra carry)
open SetArithmetic (rename)
open GraphKit (depth depth_and)
open HistoryAgreement.Graph (Ground)
open MP (sat satDepth)
open Recognize (site)
open Propositional (law)
variable {n m d k : Nat} {Γ : List (HF.Formula n)} {Δ : List (HF.Formula m)}
    {U D x y t z a b c σ : Fin n}
    {ps : List (HF.Formula 5)} {f : Fin 17 → Fin n} {g : Fin n → Fin m}

open Special.Alignment (row rowMap rowSize changeRow)
open MP.Tag (cancel mapPair mapLit conflict)
open MP.Tag.Shell (injective)
open Strong (ap)
variable {T e p i j l r a' b' i' j' t' r' w h v : Fin n}

open Special.Alignment (index indexMap indexSize)
open Source.Forcing.Decoder (four)

def accept (i e p c : Fin n) : HF.Formula n :=
  .all (.all (.all (.imp (index 1 i.succ.succ.succ 2 1 0)
    (deleted 2 1 0 e.succ.succ.succ p.succ.succ.succ c.succ.succ.succ))))

def acceptCode : HF.Formula 5 := accept 0 1 2 3

theorem acceptMap (g : Fin n → Fin m) :
    rename g (accept i e p c) = accept (g i) (g e) (g p) (g c) := by
  simp only [accept,rename,indexMap,deletedMap]
  rfl

theorem acceptSize (i e p c : Fin n) : depth (accept i e p c) ≤ 184 := by
  have h := indexSize (j:=1) (by decide) i.succ.succ.succ 2 1 0
  have u := deletedSize 2 1 0 e.succ.succ.succ p.succ.succ.succ c.succ.succ.succ
  simp only [accept,depth]
  omega

theorem acceptCodeSize : depth acceptCode ≤ 184 := acceptSize ..

theorem testAccept (i e p c : Fin n) :
    Strong.test acceptCode (four e p c e) i = accept i e p c := by
  rw [Strong.test,acceptCode,acceptMap]
  rfl

end Q5Bounds.Frontend.SetProof.Row.Rejection.Probe.Logic.Vac
end
