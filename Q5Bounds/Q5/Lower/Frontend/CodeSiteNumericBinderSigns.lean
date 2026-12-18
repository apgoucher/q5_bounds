import Q5Bounds.Q5.Lower.Frontend.CodeSiteNumericBinderFinal
import Q5Bounds.Q5.Lower.Frontend.CodeSiteNumericBinderEvery
import Q5Bounds.Q5.Lower.Frontend.CodeSiteNumericBinderSome

/-! # The two signs of a bounded quantifier

Only the small comparison b=1 is converted between semantic and compiled
formulas. Its result selects a proof of the appropriate child law in
the same context. The child's own scanner then consumes that proof.
-/
noncomputable section
namespace Q5Bounds.Frontend.SetProof.Prepared.Comparison.Root.Proof.Rest
open Q5Bounds.Q5.Lower
open LaverWA0 VonNeumannArithmetic
open YesMetaZFC.Logic FirstOrder
open Item1SchemaChallenge (sig)
open CodeInduction Row.Rejection
open Strong (Pf K pad ap carry)
open SetArithmetic (rename three)
open GraphKit (depth)
open Source.Forcing.Arithmetic.Test (pairF numeralF)
open Trail (Stage Fits Small)
open Probe.Calc (Tree)
open Row.Rejection.Flag (Register)
open MatrixEval (E P Op)
open DecoderArithmetic.Values (num)
open Prepared.Tag.Scheme (labelAt pairAt litTree)
variable {n m : Nat} {Γ : List (HF.Formula n)} {C : SortContext sig}
    {t : Stage C m} {f : Fin m → Fin n} {good : HF.Formula 1}
    {W L l M v c a b x y z h r w i j : Fin n}

open MatrixEval (exCode allCode)
open MatrixEval.Table (binder someChild allChildren one)
open MatrixEval.Coding (pair)

open Strong (fit get extra)
open GraphKit (depth_ex depth_and depth_rename)
open Prepared.Tag.Scheme (mapped)
variable {p : P} {d e k : Nat} {u : Fin n}

private theorem selected {Q : HF.Formula n}
    (every : Bool) (B : Frame Γ good W L l M v c t f)
    (ry : Register t f 6 y) (ra : Register t f 7 a) (ru : Register t f 9 u)
    (ny : AddSeed.Pf Γ (number y) 0) (na : AddSeed.Pf Γ (number a) 0)
    (nu : AddSeed.Pf Γ (number u) 0) (nw : AddSeed.Pf Γ (number w) 0)
    (hk : k ≤ 1) (lab : AddSeed.Pf Γ (numeralF w k) 0)
    (su : Small Γ L u (2^227))
    (read : Reads Γ Q (t.view f p) d) (cost : d ≤ 2^234+6) (tiny : depth Q ≤ 128)
    (src : Pf Γ (Q.imp (children every W y a u w)) 48) :
    Fits Γ (t.view f (.imp p (binderBranch every (.lit k)))) (2^235+2) := by
  let H := t.view f p
  let R := t.view f (binderBranch every (.lit k))
  change Fits Γ (H.imp R) _
  intro size
  have s := size
  rw [depth] at s
  have r := (read (by change depth H ≤ _;omega)).push H
  have guard : Pf (H::Γ) Q (max d 0+1) :=
    r.symm.use (get List.mem_cons_self) (by change price (H.imp Q) ≤ _;rw [price,depth];unfold K;omega)
  have proof := pad (ap (extra H src) guard) (show max 48 (max d 0+1)+1 ≤ 2^234+1000 by omega)
  have e := Force.addContext Γ H
  have body : Fits (H::Γ) R (2^235) := by
    cases every
    · exact emitSome (B.map e) ry ra ru (num e ny) (num e na) (num e nu) (num e nw)
        hk (Index.liftNum e lab) (su.map e) proof
    · exact emitEvery (B.map e) ry ra ru (num e ny) (num e na) (num e nu) (num e nw)
        hk (Index.liftNum e lab) proof
  exact body.imp size

theorem emitSigns : EmitSigns := by
  intro n m Γ C t f good W L l M v c y a b z w u every B ry ra rb ru ny na nb nz zero nw pos nu su src
  have yes := readYes B.base rb (AddSeed.pad nb (by decide)) nw pos
  have s := signsSize every W y a b z w u
  have price := fit (p:=signs every W y a b z w u) (s.trans (by decide))
  unfold signs at src price
  have left := selected (k:=1) every B ry ra ru ny na nu nw (by decide) pos su
    yes (by decide) (of_decide_eq_true rfl) (src.left price)
  have right := selected (k:=0) (p:=.neg (MatrixEval.Table.yes (.var 8))) (!every) B
    ry ra ru ny na nu nz (by decide) zero su yes.neg (by decide) (of_decide_eq_true rfl) (src.right price)
  exact (Stage.both left right).pad (by decide)

theorem verifiedCore : CoreChecks (combined rest) := checksOfSigns emitSigns

end Q5Bounds.Frontend.SetProof.Prepared.Comparison.Root.Proof.Rest
end
