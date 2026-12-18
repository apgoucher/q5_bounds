import Q5Bounds.Q5.Lower.Frontend.CodeArithmeticCloseStates

/-! # Uniqueness for both arithmetic operations from the two successor cases -/
noncomputable section
namespace Q5Bounds.Frontend.SetProof.Iteration
open Q5Bounds.Q5.Lower
open LaverWA0
open GroundMatrix.Terms
open AddSeed (Pf get)
open Opening
open private renameId from Q5Bounds.Q5.Lower.Frontend.CodeSetBlock

theorem proveAdd {Ω : List (HF.Formula 0)} (next : AddNext) (method : Method Ω) :
    Pf Ω Addition.uniqueF 8656 := by
  let a := AddAdvance.graph (3 : Fin 4) 2 1
  let b := AddAdvance.graph (3 : Fin 4) 2 0
  have s : Method (b :: a :: four Ω) :=
    (method.fresh.fresh.fresh.fresh.push a).push b
  have t := addAt (x:=3) (y:=2) (u:=1) (v:=0) next s
    (get (.tail _ List.mem_cons_self)) (get List.mem_cons_self)
  exact Opening.close (a:=a) (b:=b) t ((AddAdvance.graphDepth ..).le.trans (by decide))
    ((AddAdvance.graphDepth ..).le.trans (by decide))

theorem proveMul {Ω : List (HF.Formula 0)} (next : MulNext) (method : Method Ω) :
    Pf (Addition.uniqueF :: Ω) Multiplication.uniqueF 8656 := by
  let Δ := Addition.uniqueF :: Ω
  let a := MulAdvance.product (3 : Fin 4) 2 1
  let b := MulAdvance.product (3 : Fin 4) 2 0
  have s : Method (b :: a :: four Δ) :=
    ((method.push Addition.uniqueF).fresh.fresh.fresh.fresh.push a).push b
  have h : Order.closed 0 Addition.uniqueF ∈ Δ := by
    rw [Order.closed,show (Fin.elim0 : Fin 0 → Fin 0) = id from funext (fun i => i.elim0),
      renameId]
    exact List.mem_cons_self
  have law : Order.closed 4 Addition.uniqueF ∈ b :: a :: four Δ :=
    .tail _ (.tail _ (freshLaw (freshLaw (freshLaw (freshLaw h)))))
  have t := mulAt (x:=3) (y:=2) (u:=1) (v:=0) next law s
    (get (.tail _ List.mem_cons_self)) (get List.mem_cons_self)
  exact Opening.close (a:=a) (b:=b) t (MulAdvance.productDepth ..).le (MulAdvance.productDepth ..).le

theorem pureAdd (next : AddNext) : Pf assumptions Addition.uniqueF 8656 :=
  proveAdd next (Opening.ground Opening.base)

theorem pureMul (next : MulNext) :
    Pf (Addition.uniqueF :: assumptions) Multiplication.uniqueF 8656 :=
  proveMul next (Opening.ground Opening.base)

theorem arithmeticSteps (add : AddNext) (mul : MulNext) : ArithmeticSteps :=
  ArithmeticSteps.ofPure (pureAdd add) (pureMul mul) (by decide)

end Q5Bounds.Frontend.SetProof.Iteration
end
