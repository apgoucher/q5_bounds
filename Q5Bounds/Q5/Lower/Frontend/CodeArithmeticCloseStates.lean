import Q5Bounds.Q5.Lower.Frontend.CodeArithmeticCloseOpen

/-! # Comparing the last entries in two open records -/
noncomputable section
namespace Q5Bounds.Frontend.SetProof.Iteration
open Q5Bounds.Q5.Lower
open LaverWA0 VonNeumannArithmetic
open SetArithmetic (rename)
open GraphKit (depth depth_and depth_rename)
open GroundMatrix.Terms
open GroundMatrix.Terms.Addition (cap)
open AddSeed
open MulAdvance (scope up carry liftSlot witness openThree)
variable {n : Nat} {Γ : List (HF.Formula n)} {g h y x c o b u v : Fin n}

namespace Opening
variable {a i j : Fin n}

theorem sums (next : AddNext) (s : Method Γ) (ny : Pf Γ (number y) 48)
    (l : Pf Γ (AddAdvance.state g x y u i a) 0) (r : Pf Γ (AddAdvance.state h x y v j b) 0) :
    Pf Γ (.eq u v) 8348 := by
  have p := AddAdvance.unpack l
  have q := AddAdvance.unpack r
  have init := addFirst s.env y p.zero p.base p.first p.func q.zero q.base q.first q.func
  have step := next s.env p.func q.func p.all q.all
  exact s.compare (fun _ h => h) ny init step p.last q.last

private theorem productFields (p : Pf Γ (MulAdvance.state g x y c o b) 0) :
    Fields Γ g y c o b (empty b) (MulAdvance.steps g x y) :=
  fields p (AddAdvance.emptyDepth _).le (MulAdvance.stepsDepth ..).le

theorem products (next : MulNext) (law : Order.closed n Addition.uniqueF ∈ Γ)
    (s : Method Γ) (ny : Pf Γ (number y) 48)
    (l : Pf Γ (MulAdvance.state g x y u i a) 0) (r : Pf Γ (MulAdvance.state h x y v j b) 0) :
    Pf Γ (.eq u v) 8348 := by
  have p := productFields l
  have q := productFields r
  have init := mulFirst s.env y p.zero p.initial p.start p.func q.zero q.initial q.start q.func
  have step := next law s.env p.func q.func p.steps q.steps
  exact s.compare (fun _ h => h) ny init step p.last q.last

private def addRecord (x y u : Fin n) :=
  AddAdvance.state (2 : Fin (n+3)) (liftSlot x) (liftSlot y) (liftSlot u) 1 0

private theorem addDepth (x y u : Fin n) : depth (addRecord x y u) ≤ 128 :=
  (AddAdvance.stateDepth ..).le.trans (by decide)

theorem addAt (next : AddNext) (s : Method Γ)
    (a : Pf Γ (AddAdvance.graph x y u) 0) (b : Pf Γ (AddAdvance.graph x y v) 0) :
    Pf Γ (.eq u v) 8636 := by
  have l := inputs (x:=x) (y:=y) (c:=u) (R:=AddAdvance.run x y u) a
    ((AddAdvance.runDepth ..).le.trans (by decide))
  have r := inputs (x:=x) (y:=y) (c:=v) (R:=AddAdvance.run x y v) b
    ((AddAdvance.runDepth ..).le.trans (by decide))
  let L := addRecord x y u
  let R := addRecord (liftSlot x) (liftSlot y) (liftSlot v)
  have right : Pf (scope Γ L) (ex (ex (ex R))) 72 := carry r.2 L
  refine openBoth (L:=L) (R:=R) (u:=u) (v:=v) s l.1 l.2 right
    (addDepth ..) (addDepth ..) (fun E ny p q => ?_)
  exact sums (g:=5) (h:=2) (x:=twice x) (y:=twice y) (u:=twice u) (v:=twice v)
    (i:=4) (a:=3) (j:=1) (b:=0) next E ny p q

theorem mulAt (next : MulNext) (law : Order.closed n Addition.uniqueF ∈ Γ) (s : Method Γ)
    (a : Pf Γ (MulAdvance.product x y u) 0) (b : Pf Γ (MulAdvance.product x y v) 0) :
    Pf Γ (.eq u v) 8636 := by
  have l := inputs (x:=x) (y:=y) (c:=u) (R:=MulAdvance.run x y u) a
    (MulAdvance.runDepth ..).le
  have r := inputs (x:=x) (y:=y) (c:=v) (R:=MulAdvance.run x y v) b
    (MulAdvance.runDepth ..).le
  let L := MulAdvance.record x y u
  let R := MulAdvance.record (liftSlot x) (liftSlot y) (liftSlot v)
  have right : Pf (scope Γ L) (ex (ex (ex R))) 72 := carry r.2 L
  refine openBoth (L:=L) (R:=R) (u:=u) (v:=v) s l.1 l.2 right
    (MulAdvance.recordDepth ..) (MulAdvance.recordDepth ..) (fun E ny p q => ?_)
  exact products (g:=5) (h:=2) (x:=twice x) (y:=twice y) (u:=twice u) (v:=twice v)
    (i:=4) (a:=3) (j:=1) (b:=0) next (keep (keep law L) R) E ny p q

end Opening
end Q5Bounds.Frontend.SetProof.Iteration
end
