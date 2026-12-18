import Q5Bounds.Q5.Lower.Frontend.CodeRowFlagOpenValue
import Q5Bounds.Q5.Lower.Frontend.CodeRowFlagPremise

/-! # Replaying a product row as a bounded equality

The three pairs use the literal witnesses read from the address.
The five arithmetic nodes reuse the same numeral one for each
successor. The resulting expression has height eight.
-/
noncomputable section
namespace Q5Bounds.Frontend.SetProof.Row.Rejection.Flag
open Q5Bounds.Q5.Lower
open LaverWA0 VonNeumannArithmetic
open CodeInduction DecoderArithmetic
open GraphKit (depth)
open MP.Witness.Reach (Base)
open Strong (Pf)
open Probe.Calc (Tree)
open Item1SchemaChallenge (sig)
open YesMetaZFC.Logic FirstOrder
open MatrixEval.Table (one plus times)
variable {n m : Nat} {Γ : List (HF.Formula n)}
    {B : SortContext sig} {t : Trail.Stage B m} {ρ : Fin m → Fin n} {k : Nat}
    {a D M q o i j p z s v u w x y : Fin n}

theorem equalitySize (r : Trail.Prepared t) (ρ : Fin m → Fin n) (k : Nat) :
    depth (t.view ρ (equality k)) ≤ 2^50 := by
  apply (r.bound ρ (equality k)).trans
  rw [show Line.ScreenDepth.cost (equality k) = Line.ScreenDepth.cost (equality 0) by rfl]
  decide +kernel

theorem writeEquality (A : Base Γ) (r : Trail.Prepared t)
    (ra : Register t ρ k a) (rD : Register t ρ 3 D)
    (rM : Register t ρ 4 M) (rq : Register t ρ 11 q)
    (b : ValueRows Γ a M q D o i j p y z s v u w x) :
    Pf Γ (t.view ρ (equality k)) (2^230) := by
  have h := b.idx.tree ra
  have unit {e : Nat} : Tree Γ t.slots ρ t.reg one x e :=
    .lit b.nx.arithmetic (by decide) b.one.arithmetic
  have g : Tree Γ t.slots ρ t.reg
      (plus (times (.var 11) (plus (times (.var 4) (plus (index k) one)) one)) one) D 8 :=
    Tree.add (x:=w) (y:=x) b.nD.arithmetic b.sw.arithmetic
      (Tree.mul (x:=q) (y:=u) b.nw.arithmetic b.qm.arithmetic (.reg rq b.nq.arithmetic)
        (Tree.add (x:=v) (y:=x) b.nu.arithmetic b.sv.arithmetic
          (Tree.mul (x:=M) (y:=s) b.nv.arithmetic b.ms.arithmetic (.reg rM b.nM.arithmetic)
            (Tree.add (x:=z) (y:=x) b.idx.nl.arithmetic b.sz.arithmetic h unit)) unit)) unit
  exact Tree.checkVar (t:=t) A rD b.nD.arithmetic g (by decide)
    ((equalitySize r ρ k).trans (by decide))

open private Line.rename_comp from Q5Bounds.Q5.Lower.Frontend.CodeLineTheory

theorem writeProduct (A : Base Γ) (r : Trail.Prepared t)
    (ra : Register t ρ k a) (rD : Register t ρ 3 D)
    (rM : Register t ρ 4 M) (rq : Register t ρ 11 q)
    (na : Pf Γ (number a) 512) (nD : Pf Γ (number D) 512)
    (nM : Pf Γ (number M) 512) (nq : Pf Γ (number q) 48)
    (h : Pf Γ (value a M q D) 572) : Pf Γ (t.view ρ (equality k)) (2^232) := by
  refine Strong.pad (openValue (Q:=t.view ρ (equality k)) (h:=2^230)
    A na nD nM nq h (equalitySize r ρ k) ?_) (by decide)
  intro m Δ f inc o i j p y z s v u w x b
  rw [Trail.Stage.view,Line.rename_comp]
  exact writeEquality (A.map inc) r (ra.map f) (rD.map f) (rM.map f) (rq.map f) b

end Q5Bounds.Frontend.SetProof.Row.Rejection.Flag
end
