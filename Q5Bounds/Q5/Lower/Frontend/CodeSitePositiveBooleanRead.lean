import Q5Bounds.Q5.Lower.Frontend.CodeSitePositiveProofChecks
import Q5Bounds.Q5.Lower.Frontend.CodeGuardRewrite

/-! # Compositional reading of truth bits in bounded tests -/
noncomputable section
namespace Q5Bounds.Frontend.SetProof.Prepared.Comparison.Root.Proof
open Q5Bounds.Q5.Lower
open LaverWA0 VonNeumannArithmetic
open YesMetaZFC.Logic FirstOrder
open Item1SchemaChallenge (sig)
open CodeInduction Row.Rejection
open Strong (Pf K pad fit carry ap extra get)
open SetArithmetic (rename)
open GraphKit (depth depth_ex depth_and depth_rename)
open Probe.Logic.Special.Alignment (Address index indexMap indexSize)
open Probe.Logic.Special
open Source.Forcing.Arithmetic.Test (pairF numeralF tagged)
open Row.MP.Witness.Reach (Base)
open Trail (Stage Fits Small done)
open Probe.Calc (Tree avoids)
open Row.Rejection.Flag (Register)
open MatrixEval (E P)
open MatrixEval.Coding (pair)
open DecoderArithmetic.Values (num)
open private Line.rename_ex Line.rename_and Line.rename_number Line.rename_num Line.rename_pair
  Line.rename_comp from Q5Bounds.Q5.Lower.Frontend.CodeLineTheory
variable {n m o d e k j : Nat} {Γ : List (HF.Formula n)} {Δ : List (HF.Formula o)}
    {g : Fin n → Fin o} {C : SortContext sig} {t : Stage C m} {f : Fin m → Fin n}
    {good : HF.Formula 1} {W L l M v c a b x y z h r w i : Fin n}
    {α β γ : E} {p q : P}

open Prepared.Tag.Scheme (labelAt pairAt litTree)
open SetArithmetic (three)

open GuardRewrite (Bi)
open Row.Propositional (law)
variable {U V : HF.Formula n} {u a' b' c' : Fin n}

variable {X Y : HF.Formula n}

/-- The small formula is equivalent to the corresponding compiled test.
The surrounding test supplies the size estimate. -/
def Reads (Γ : List (HF.Formula n)) (U X : HF.Formula n) (d : Nat) :=
  depth X ≤ 2^245 → Bi Γ U X K d

theorem Reads.apply (a : Reads Γ U X d) (src : Pf Γ U e) (s : depth U ≤ 128) :
    Fits Γ X (max d e+1) := by
  intro size
  exact (a size).use src (by simp only [price,depth,K];omega)

theorem Reads.neg (a : Reads Γ U X d) :
    Reads Γ (.imp U .bot) (.imp X .bot) (d+6) := by
  intro s
  exact (a (by rw [depth] at s;omega)).not

theorem Reads.both (a : Reads Γ U X d) (b : Reads Γ V Y e) :
    Reads Γ (andF U V) (andF X Y) (max d e+19) := by
  intro s
  rw [depth_and] at s
  exact (a (by omega)).and (b (by omega))

theorem Reads.either (a : Reads Γ U X d) (b : Reads Γ V Y e) :
    Reads Γ (orF U V) (orF X Y) (max d e+13) := by
  intro s
  change depth ((X.imp .bot).imp Y) ≤ _ at s
  simp only [depth] at s
  exact (a (by omega)).or (b (by omega))

theorem Reads.arrow (a : Reads Γ U X d) (b : Reads Γ V Y e) :
    Reads Γ (U.imp V) (X.imp Y) (max d e+7) := by
  intro s
  rw [depth] at s
  exact (a (by omega)).imp (b (by omega))

theorem Reads.iff (a : Reads Γ U X d) (b : Reads Γ V Y e) :
    Reads Γ (law U V) (law X Y) (max d e+26) := by
  intro s
  simp only [law,depth_and,depth] at s
  exact (a (by omega)).iff (b (by omega))

theorem Reads.pad (a : Reads Γ U X d) (h : d ≤ e) : Reads Γ U X e :=
  fun s => (a s).pad h

theorem readYes (A : Base Γ) (reg : Register t f j b)
    (nb : AddSeed.Pf Γ (number b) 512) (nw : AddSeed.Pf Γ (number w) 0)
    (one : AddSeed.Pf Γ (numeralF w 1) 0) :
    Reads Γ (.eq b w) (t.view f (MatrixEval.Table.yes (.var j))) (2^234) := by
  have l : Tree Γ t.slots f t.reg (.var j) b 3 := .reg reg nb
  have r := litTree (st:=t) (ρ:=f) (d:=4) nw one (by decide)
  let U := HF.Formula.eq b w
  let V := t.view f (P.eq (.var j) (.lit 1))
  intro size
  change depth V ≤ _ at size
  have hr : price (U.imp V) ≤ K := by simp only [price,K,depth,U];omega
  have hl : price (V.imp U) ≤ K := by simp only [price,K,depth,U];omega
  let left := Force.addContext Γ U
  let right := Force.addContext Γ V
  have u : Pf (U::Γ) V (2^230) := Tree.checkEq (t:=t) (A.map left)
    (l.map left) (r.map left) (AddSeed.get List.mem_cons_self) (by decide) (by decide) size
  have v := Prepared.Tag.Scheme.Offset.readEqual (st:=t) (A.map right)
    (l.map right) (r.map right) (get List.mem_cons_self) size
  exact Bi.ofProofs (u.impI.enlarge (max_le le_rfl hr) (by decide))
    (v.impI.enlarge (max_le le_rfl hl) (by decide))

end Q5Bounds.Frontend.SetProof.Prepared.Comparison.Root.Proof
end
