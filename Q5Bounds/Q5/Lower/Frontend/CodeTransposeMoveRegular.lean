import Q5Bounds.Q5.Lower.Frontend.CodeTransposeMoveCopy
import Q5Bounds.Q5.Lower.Frontend.CodeJointLiveRegular

/-! # Bounding the outputs of an admissible graph at earlier keys

At i ∈ τ use the level U supplied by regularity. Every member of i
belongs to U by the hierarchy law. Agreement of two copies of the same
graph supplies functionality, and admissibility puts every output in τ.
Thus the bound from regularity applies to the whole prefix at once.
-/
noncomputable section
namespace Q5Bounds.Frontend.SetProof.Greatest.Permutation.Mixed
open Q5Bounds.Q5.Lower
open LaverWA0 VonNeumannArithmetic
open CodeInduction
open Force (Pf K N get ap pad carry comp)
open GraphKit (depth depth_and depth_ex depth_rename)
open GraphKit.Orders (coordinateF dep_coord)
open SetArithmetic (rename)
open Q5Bounds.Frontend.SetProof.Order (extra EqEnv)
open Order.Compose (Hit Goal done iffF renCoord)
open Q5Bounds.Choice.SetForcing.Certificate (tripleF)
open Decide
open private Line.rename_and Line.rename_ex from Q5Bounds.Q5.Lower.Frontend.CodeLineTheory

variable {n m d : Nat} {Γ : List (HF.Formula n)} {Δ : List (HF.Formula m)}
  {f : Fin n → Fin m} {M S b c p t τ β G i j : Fin n}

open Order.Compose (sub Ground uniform level regularAt ordOfReg ordinalDown regDepth)
open GraphKit.Orders (regularF)
open Search.Reflection.Operation.Forward.Joint
open private Line.rename_comp from Q5Bounds.Q5.Lower.Frontend.CodeLineTheory
variable {U r x y : Fin n}

def outputsBelow (G i r : Fin n) :=
  HF.Formula.all (.all (.imp (.mem 1 i.succ.succ)
    (.imp (entry G.succ.succ 1 0) (.mem 0 r.succ.succ))))

def boundedOutputs (G i τ : Fin n) :=
  ex (andF (.mem 0 τ.succ) (outputsBelow G.succ i.succ 0))

theorem outputsSize (G i τ : Fin n) : depth (boundedOutputs G i τ) ≤ 100 := by
  simp only [boundedOutputs,outputsBelow,depth_and,depth_ex,Table.depEntry,depth]
  decide

private theorem outputAt (g : Pf Γ (Table.admissible G τ β) 0)
    (l : Hit Γ (sub i U) (2^100+30)) (a : Hit Γ (Live.clause G U τ r) 24)
    (old : Pf Γ (.mem x i) 0) (e : Pf Γ (entry G x y) 0) :
    Pf Γ (.mem y r) (2^100+36) := by
  have h := Hit.mk g ((Table.depGraph ..).le.trans (by decide))
  have v : Pf Γ (.mem y τ) 53 := (((h.atSlot x).atSlot y).ap e).right.left.pf
  have k := ((l.atSlot x).ap old).pf
  exact (((((a.atSlot x).atSlot y).ap k).ap v).ap e).pf

private theorem allOutputs (g : Pf Γ (Table.admissible G τ β) 0)
    (l : Hit Γ (sub i U) (2^100+30)) (a : Hit Γ (Live.clause G U τ r) 24) :
    Goal Γ (outputsBelow G i r) (2^100+48) := by
  let P := HF.Formula.mem 1 i.succ.succ
  let Q := entry G.succ.succ 1 0
  let j := comp (Order.Compose.up Γ) (Order.added P _)
  let k := comp j (plusHyp _ Q)
  have v := carry k g
  rw [Table.renAdm] at v
  have b := outputAt (x:=1) (y:=0) (i:=i.succ.succ) (U:=U.succ.succ) (r:=r.succ.succ)
    v (l.map k) (a.map k) (get (.tail _ List.mem_cons_self)) (get List.mem_cons_self)
  exact (done b).imp.imp.all.all

private theorem boundAtTest (g : Pf Γ (Table.admissible G τ β) 0)
    (func : Pf Γ (functional G) 12519) (l : Hit Γ (sub i U) (2^100+30))
    (test : Hit Γ (Live.test U τ) 24) : Pf Γ (boundedOutputs G i τ) (2^100+132) := by
  have k := test.atSlot G
  rw [rename,Live.bound,Line.rename_comp,SetArithmetic.three_map] at k
  have b : Hit Γ (ex (andF (.mem 0 τ.succ) (Live.clause G.succ U.succ τ.succ 0)))
      12520 := k.ap func
  let P := andF (.mem 0 τ.succ) (Live.clause G.succ U.succ τ.succ 0)
  let f := Order.added P Γ
  have u := carry f g
  rw [Table.renAdm] at u
  have v := allOutputs (i:=i.succ) (U:=U.succ) (r:=0) u (l.map f) b.opened.right
  refine b.elim (p:=boundedOutputs G i τ) (e:=2^100+84) ?_
    ((outputsSize ..).trans (by decide))
  change Goal _ (boundedOutputs G.succ i.succ τ.succ) _
  refine Goal.witness 0 ?_
  exact (done b.opened.left.pf).leftRight v

private theorem atCoordinate (co : Pf Γ (coordinateF τ) 0) (lt : Pf Γ (.mem i τ) 24) :
    Hit Γ (Live.request i τ) 99 := by
  have r := Hit.mk (regularAt co) ((regDepth ..).trans (by decide))
  rw [regularF,GraphKit.Orders.regular,Line.rename_and] at r
  have p := r.right.right.right.atSlot i
  simp only [rename,Line.rename_ex,Line.rename_and,Line.rename_comp,SetArithmetic.two_map,
    SetArithmetic.three_map] at p
  exact p.ap lt

theorem regularOutputs (k : Ground Γ) (ext : Ext Γ)
    (law : Order.closed n Table.equalAx ∈ Γ) (co : Pf Γ (coordinateF τ) 0)
    (lt : Pf Γ (.mem i τ) 24) (g : Pf Γ (Table.admissible G τ β) 0) :
    Pf Γ (boundedOutputs G i τ) (2^100+180) := by
  have func : Pf Γ (functional G) 12519 := Table.fixedGraph k.equality ext law g g
  have request := atCoordinate co lt
  let P := andF (level i.succ 0) (Live.test 0 τ.succ)
  let j := Order.added P Γ
  have o := ordinalDown (ordOfReg (regularAt co)) lt
  have lev := (k.map j).uniformAt (s:=i.succ) (carry j o)
  have l := (lev.values request.opened.left.pf).left
  have u := carry j g
  rw [Table.renAdm] at u
  have b := boundAtTest u (carry j func) l request.opened.right
  exact request.elim (p:=boundedOutputs G i τ) (done b)
    ((outputsSize ..).trans (by decide))

end Q5Bounds.Frontend.SetProof.Greatest.Permutation.Mixed
end
