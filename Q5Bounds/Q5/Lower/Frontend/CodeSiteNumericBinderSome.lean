import Q5Bounds.Q5.Lower.Frontend.CodeSiteNumericBinderRead

/-! # Emitting one witness for a bounded existential row

The comparison with the term bound also proves the witness fits
the scanner. Install it in register 10 and use the same child entry
at the extended assignment. -/
noncomputable section
namespace Q5Bounds.Frontend.SetProof.Prepared.Comparison.Root.Proof.Rest
open Q5Bounds.Q5.Lower
open LaverWA0 VonNeumannArithmetic
open YesMetaZFC.Logic FirstOrder
open Item1SchemaChallenge (sig)
open CodeInduction Row.Rejection
open Strong (Pf K pad carry)
open GraphKit (depth depth_and depth_ex)
open Source.Forcing.Arithmetic.Test (numeralF)
open Trail (Stage Fits Small)
open Probe.Calc (Tree)
open Row.Rejection.Flag (Register)
open DecoderArithmetic.Values (num)
variable {n m k : Nat} {Γ : List (HF.Formula n)} {C : SortContext sig}
    {t : Stage C m} {f : Fin m → Fin n} {good : HF.Formula 1}
    {W L l M v c a y w i u : Fin n}

private theorem atIndex (B : Frame Γ good W L l M v c t f)
    (ry : Register t f 6 y) (ra : Register t f 7 a) (ru : Register t f 9 u)
    (ny : AddSeed.Pf Γ (number y) 0) (na : AddSeed.Pf Γ (number a) 0)
    (nu : AddSeed.Pf Γ (number u) 0) (nw : AddSeed.Pf Γ (number w) 0)
    (hk : k ≤ 1) (lab : AddSeed.Pf Γ (numeralF w k) 0) (su : Small Γ L u (2^227))
    (ni : AddSeed.Pf Γ (number i) 0) (low : Pf Γ (.mem i u) 0)
    (hit : Pf Γ (child W y a i w) 0) :
    Fits Γ (t.view f (MatrixEval.Table.someChild (.lit k))) (2^233) := by
  have si := below B ni nu su low
  have U := B.push i (show 4 < 10 by decide)
  have ri : Register (t.push 10) (Fin.cases i f) 10 i := ⟨.here,rfl,rfl⟩
  have ti : Tree Γ (t.push 10).slots (Fin.cases i f) (t.push 10).reg (.var 10) i 0 :=
    .reg ri (AddSeed.pad ni (by decide))
  have tu : Tree Γ (t.push 10).slots (Fin.cases i f) (t.push 10).reg (.var 9) u 0 :=
    .reg (ru.push i (by decide : 9 ≠ 10)) (AddSeed.pad nu (by decide))
  have left := Tree.checkLess (t:=t.push 10) B.base ti tu low.arithmetic
    (by decide) (by decide)
  have right := writeChild U (ry.push i (by decide)) (ra.push i (by decide)) ri
    ny na ni nw hk lab hit
  exact (Stage.pick (j:=10) B.lim si (Stage.both left right)).pad (by decide)

theorem emitSome (B : Frame Γ good W L l M v c t f)
    (ry : Register t f 6 y) (ra : Register t f 7 a) (ru : Register t f 9 u)
    (ny : AddSeed.Pf Γ (number y) 0) (na : AddSeed.Pf Γ (number a) 0)
    (nu : AddSeed.Pf Γ (number u) 0) (nw : AddSeed.Pf Γ (number w) 0)
    (hk : k ≤ 1) (lab : AddSeed.Pf Γ (numeralF w k) 0) (su : Small Γ L u (2^227))
    (src : Pf Γ (children false W y a u w) (2^234+1000)) :
    Fits Γ (t.view f (MatrixEval.Table.someChild (.lit k))) (2^235) := by
  simp only [children,Bool.false_eq_true,if_false] at src
  have h := childrenSize false W y a u w
  simp only [children,Bool.false_eq_true,if_false] at h
  refine Fits.pad (openWitness (d:=2^233+96) src (h.trans (by decide)) ?_) (by decide)
  intro Θ e pair
  rw [depth_ex] at h
  refine parts (d:=2^233+48) pair (by omega) ?_
  intro Δ j ni rest
  rw [depth_and] at h
  refine parts (d:=2^233) rest (by omega) ?_
  intro Ξ r low hit
  have g := Force.comp (Force.comp e j) r
  exact atIndex (i:=0) (B.map g) (ry.map Fin.succ) (ra.map Fin.succ) (ru.map Fin.succ)
    (num g ny) (num g na) (num g nu) (num g nw) hk (Index.liftNum g lab) (su.map g)
    (num r ni.arithmetic) low hit

end Q5Bounds.Frontend.SetProof.Prepared.Comparison.Root.Proof.Rest
end
