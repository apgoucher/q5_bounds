import Q5Bounds.Q5.Lower.Frontend.CodeSiteNumericBinderRows

/-! # The numerical witness and signed child calls for a bounded quantifier -/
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
open private Line.rename_ex Line.rename_and Line.rename_plus Line.rename_prod
  Line.rename_num Line.rename_pair from Q5Bounds.Q5.Lower.Frontend.CodeLineTheory
open private renameId from Q5Bounds.Q5.Lower.Frontend.CodeSetBlock
variable {n m : Nat} {Γ : List (HF.Formula n)} {C : SortContext sig}
    {t : Stage C m} {f : Fin m → Fin n} {good : HF.Formula 1}
    {W L l M v c a b x y z h r w i j : Fin n}

open Strong (fit get)
open GraphKit (depth_ex depth_and)
open MatrixEval.Coding (pair)
open MatrixEval.Table (one)

def EmitSigns : Prop :=
  ∀ {n m : Nat} {Γ : List (HF.Formula n)} {C : SortContext sig}
    {t : Stage C m} {f : Fin m → Fin n} {good : HF.Formula 1}
    {W L l M v c y a b z w u : Fin n} (every : Bool),
    Frame Γ good W L l M v c t f →
    Register t f 6 y → Register t f 7 a → Register t f 8 b → Register t f 9 u →
    AddSeed.Pf Γ (number y) 0 → AddSeed.Pf Γ (number a) 0 → AddSeed.Pf Γ (number b) 0 →
    AddSeed.Pf Γ (number z) 0 → AddSeed.Pf Γ (numeralF z 0) 0 →
    AddSeed.Pf Γ (number w) 0 → AddSeed.Pf Γ (numeralF w 1) 0 →
    AddSeed.Pf Γ (number u) 0 → Small Γ L u (2^227) →
    Pf Γ (signs every W y a b z w u) 24 →
    Fits Γ (t.view f (.both (.imp (MatrixEval.Table.yes (.var 8)) (binderBranch every one))
      (.imp (.neg (MatrixEval.Table.yes (.var 8))) (binderBranch (!every) (.lit 0))))) (2^236)

namespace Quantifier

theorem finish (emit : EmitSigns) {u : Fin n} (every : Bool) (B : Frame Γ good W L l M v c t f)
    (rx : Register t f 5 x) (ry : Register t f 6 y)
    (ra : Register t f 7 a) (rb : Register t f 8 b)
    (nx : AddSeed.Pf Γ (number x) 0) (ny : AddSeed.Pf Γ (number y) 0)
    (na : AddSeed.Pf Γ (number a) 0) (nb : AddSeed.Pf Γ (number b) 0)
    (nz : AddSeed.Pf Γ (number z) 0) (zero : AddSeed.Pf Γ (numeralF z 0) 0)
    (nw : AddSeed.Pf Γ (number w) 0) (one' : AddSeed.Pf Γ (numeralF w 1) 0)
    (ni : AddSeed.Pf Γ (number i) 0) (p : AddSeed.Pf Γ (pairF z a i) 0)
    (nj : AddSeed.Pf Γ (number j) 0) (q : AddSeed.Pf Γ (pairF z i j) 0)
    (H : Pf Γ (andF (entryF 0 W x j u) (signs every W y a b z w u)) 0) :
    Fits Γ (t.view f (binderResult every)) (2^236+2^230) := by
  have sz := entrySize (k:=0) (by decide) W x j u
  have zs := signsSize every W y a b z w u
  have h := fit (p:=andF (entryF 0 W x j u) (signs every W y a b z w u))
    (by rw [depth_and];omega)
  let R := entryF 0 W x j u
  let Θ := R :: Γ
  let Ξ := number u :: Θ
  have extend := Force.addContext Γ R
  have step := Force.addContext Θ (number u)
  have e := Force.comp extend step
  have su : Small Θ L u (2^227) :=
    (B.map extend).smallOutput (by decide : 0 ≤ 1)
      ((num extend nx).enlarge (by decide) (by decide))
      ((num extend nj).enlarge (by decide) (by decide)) (get (d:=0) List.mem_cons_self)
  have nu : AddSeed.Pf Ξ (number u) 0 := AddSeed.get List.mem_cons_self
  have valid := carry e (H.right h)
  change Pf Ξ (rename id (signs every W y a b z w u)) 24 at valid
  rw [renameId] at valid
  have B' := (B.map e).push u (show 4 < 9 by decide)
  let t' := t.push 9
  let f' : Fin (m+1) → Fin n := fun i => Fin.cases u f i
  have ru : Register t' f' 9 u := ⟨.here,rfl,rfl⟩
  have branch := emit every B' (ry.push u (by decide)) (ra.push u (by decide))
    (rb.push u (by decide)) ru (num e ny) (num e na) (num e nb) (num e nz)
    (Index.liftNum e zero) (num e nw) (Index.liftNum e one') nu (su.map step) valid
  have tz := litTree (st:=t') (ρ:=f') (d:=14) (num e nz) (Index.liftNum e zero) (by decide)
  have ta : Tree Ξ t'.slots f' t'.reg (.var 7) a 14 :=
    .reg (ra.push u (by decide)) (AddSeed.pad (num e na) (by decide))
  have pp := DecoderArithmetic.Values.carry e p
  have qq := DecoderArithmetic.Values.carry e q
  rw [Line.rename_pair] at pp qq
  have first := Tree.node (AddSeed.pad (num e ni) (by decide)) (AddSeed.pad pp (by decide)) tz ta
  have stack := Tree.node (AddSeed.pad (num e nj) (by decide)) (AddSeed.pad qq (by decide))
    (tz.raise (by decide : 14 ≤ 15)) first
  have head := B'.write (by decide : 0 ≤ 1)
    (.reg (rx.push u (by decide : 5 ≠ 9)) (AddSeed.pad (num e nx) (by decide))) stack
    (.reg ru (AddSeed.pad nu (by decide))) (by decide : 5 ≠ 11)
    ⟨trivial,trivial,(by decide : 7 ≠ 11)⟩ (by decide : 9 ≠ 11)
    (get (d:=0) (.tail _ List.mem_cons_self))
  have out := Stage.pick (j:=9) B.lim (su.map step) (Stage.both head branch)
  intro small
  exact pad (((out small).inlineProof su.num).inlineProof (H.left h)) (by decide)

end Quantifier
end Q5Bounds.Frontend.SetProof.Prepared.Comparison.Root.Proof.Rest
end
