import Q5Bounds.Q5.Lower.Frontend.CodeSiteNumericBinderRead

/-! # Emitting the universal branch of a bounded numerical quantifier

Register 10 ranges over the entire table bound. The strict comparison
supplies the additional membership proof needed to specialise the
answer table at that same number.
-/
noncomputable section
namespace Q5Bounds.Frontend.SetProof.Prepared.Comparison.Root.Proof.Rest
open Q5Bounds.Q5.Lower
open LaverWA0 VonNeumannArithmetic
open YesMetaZFC.Logic FirstOrder
open Item1SchemaChallenge (sig)
open CodeInduction Row.Rejection
open Strong (Pf K pad ap carry)
open SetArithmetic (rename)
open GraphKit (depth)
open Source.Forcing.Arithmetic.Test (numeralF)
open Trail (Stage Fits)
open Probe.Calc (Tree)
open Row.Rejection.Flag (Register)
open MatrixEval.Coding (pair)
open DecoderArithmetic.Values (num)
open private Line.rename_number from Q5Bounds.Q5.Lower.Frontend.CodeLineTheory
variable {n m k : Nat} {Γ : List (HF.Formula n)} {C : SortContext sig}
    {t : Stage C m} {f : Fin m → Fin n} {good : HF.Formula 1}
    {W L l M v c a y u w i : Fin n}

private theorem emitEveryAt (B : Frame Γ good W L l M v c t f)
    (ry : Register t f 6 y) (ra : Register t f 7 a) (ru : Register t f 9 u)
    (ri : Register t f 10 i)
    (ny : AddSeed.Pf Γ (number y) 0) (na : AddSeed.Pf Γ (number a) 0)
    (nu : AddSeed.Pf Γ (number u) 0) (ni : AddSeed.Pf Γ (number i) 0)
    (nw : AddSeed.Pf Γ (number w) 0) (hk : k ≤ 1) (lab : AddSeed.Pf Γ (numeralF w k) 0)
    (src : Pf Γ (.imp (.mem i u) (child W y a i w)) (2^234+1003)) :
    Fits Γ (t.view f (.imp (.lt (.var 10) (.var 9))
      (MatrixEval.Table.f (.var 6) (pair (.var 10) (.var 7)) (.lit k)))) (2^234+1100) := by
  intro size
  let H := t.view f (.lt (.var 10) (.var 9))
  let J := t.view f (MatrixEval.Table.f (.var 6) (pair (.var 10) (.var 7)) (.lit k))
  change depth (H.imp J) ≤ 2^245 at size
  have small : depth H ≤ 2^245 := by rw [depth] at size; omega
  have e := Force.addContext Γ H
  have lt := Tree.readLess (t:=t) (B.base.map e)
    (.reg ri (num e ni).arithmetic) (.reg ru (num e nu).arithmetic)
    (Strong.get List.mem_cons_self) small
  have ans := ap (Strong.extra H src) lt
  have out := writeChild (B.map e) ry ra ri (num e ny) (num e na) (num e ni) (num e nw)
    hk (Index.liftNum e lab) ans
  exact pad (Fits.imp (a:=H) (b:=J) out size) (by decide)

theorem emitEvery (B : Frame Γ good W L l M v c t f)
    (ry : Register t f 6 y) (ra : Register t f 7 a) (ru : Register t f 9 u)
    (ny : AddSeed.Pf Γ (number y) 0) (na : AddSeed.Pf Γ (number a) 0)
    (nu : AddSeed.Pf Γ (number u) 0) (nw : AddSeed.Pf Γ (number w) 0)
    (hk : k ≤ 1) (lab : AddSeed.Pf Γ (numeralF w k) 0)
    (src : Pf Γ (children true W y a u w) (2^234+1000)) :
    Fits Γ (t.view f (MatrixEval.Table.allChildren (.lit k))) (2^235) := by
  refine Fits.pad (Stage.bounded (j:=10) (d:=2^234+1100)
    (p:=.imp (.lt (.var 10) (.var 9))
      (MatrixEval.Table.f (.var 6) (pair (.var 10) (.var 7)) (.lit k))) B.lim ?_) (by decide)
  intro o Δ g e i si
  have row := carry e src
  have cost : price (children true W y a u w) ≤ K := by
    have s := childrenSize true W y a u w
    unfold price K
    omega
  simp only [children, if_true] at row cost
  have h := row.specialise i cost
  rw [rename,Line.rename_number,rename,rename,childMap] at h
  have ans : Pf Δ (.imp (.mem i (g u)) (child (g W) (g y) (g a) i (g w))) (2^234+1003) :=
    ap h si.num
  let B' := (B.map e).push i (show 4 < 10 by decide)
  exact emitEveryAt B' ((ry.map g).push i (by decide)) ((ra.map g).push i (by decide))
    ((ru.map g).push i (by decide)) ⟨.here,rfl,rfl⟩ (num e ny) (num e na)
    (num e nu) si.num.arithmetic (num e nw) hk (Index.liftNum e lab) ans

end Q5Bounds.Frontend.SetProof.Prepared.Comparison.Root.Proof.Rest
end
