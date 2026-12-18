import Q5Bounds.Q5.Lower.Frontend.CodeSiteNumericRestArith

/-! # The two arithmetic tests from the actual common predicate -/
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

namespace Arithmetic

private theorem liftPair {Δ : List (HF.Formula m)} {g : Fin n → Fin m}
    (e : Force.extend g Γ Δ) (p : AddSeed.Pf Γ (pairF x y z) 0) :
    AddSeed.Pf Δ (pairF (g x) (g y) (g z)) 0 := by
  have h := DecoderArithmetic.Values.carry e p
  rw [Line.rename_pair] at h
  exact h

/-- The outer application tag is always 2. The function tag reuses the
same representative for addition and uses the next numeral for multiplication. -/
theorem check (mul : Bool) (cl : Clause good (role mul)) :
    Check good (MatrixEval.Table.tm (tag mul) (.bin (op mul) (.var 9) (.var 10))) (2^242) := by
  refine Check.pad (binary (d:=2^238) ?_) (by decide)
  intro n m Γ C t f W L l M v c B x y a b rx ry ra rb sx sy sa sb
  refine Fits.pad (labelAt (j:=0) (d:=2^237+400000) B.base (by decide) ?_) (by decide)
  intro r1 Δ1 g1 e1 z nz zero
  refine Fits.pad (labelAt (j:=2) (d:=2^237+350000) (B.base.map e1) (by decide) ?_) (by decide)
  intro r2 Δ2 g2 e2 h nh two
  have m2 := Force.comp e1 e2
  refine Fits.pad (labelAt (j:=3) (d:=2^237+300000) (B.base.map m2) (by decide) ?_) (by decide)
  intro r3 Δ3 g3 e3 w nw three'
  have m3 := Force.comp m2 e3
  refine Fits.pad (pairAt (d:=2^237+250000) (B.base.map m3)
    (sy.map m3).num.arithmetic (AddSeed.pad (num (Force.comp e2 e3) nz) (by decide)) ?_) (by decide)
  intro r4 Δ4 g4 e4 i ni first
  have m4 := Force.comp m3 e4
  refine Fits.pad (pairAt (d:=2^237+200000) (B.base.map m4) (sx.map m4).num.arithmetic
    (AddSeed.pad ni (by decide)) ?_) (by decide)
  intro r5 Δ5 g5 e5 j nj second
  have m5 := Force.comp m4 e5
  have h5 := Force.comp e3 (Force.comp e4 e5)
  have n5 : AddSeed.Pf Δ5 (number (if mul then g5 (g4 w) else g5 (g4 (g3 h)))) 512 := by
    have n₂ := AddSeed.pad (num h5 nh) (by decide : 0 ≤ 512)
    have n₃ := AddSeed.pad (num (Force.comp e4 e5) nw) (by decide : 0 ≤ 512)
    cases mul
    · exact n₂
    · exact n₃
  refine Fits.pad (pairAt (d:=2^237+150000) (B.base.map m5) n5
    (AddSeed.pad nj (by decide)) ?_) (by decide)
  intro r6 Δ6 g6 e6 k nk third
  have m6 := Force.comp m5 e6
  refine Fits.pad (pairAt (d:=2^237+100000) (B.base.map m6)
    (AddSeed.pad (num (Force.comp h5 e6) nh) (by decide)) (AddSeed.pad nk (by decide)) ?_) (by decide)
  intro r7 Δ7 g7 e7 out no outer
  have m7 := Force.comp m6 e7
  let F := g7 ∘ g6 ∘ g5 ∘ g4 ∘ g3 ∘ g2 ∘ g1
  let f' := F ∘ f
  have t5 := Force.comp e6 e7
  have t4 := Force.comp e5 t5
  have t3 := Force.comp e4 t4
  have t2 := Force.comp e3 t3
  have t1 := Force.comp e2 t2
  have p0 := Index.liftNum t1 zero
  have p2 := Index.liftNum t2 two
  have p3 := Index.liftNum t3 three'
  have p4 := liftPair t4 first
  have p5 := liftPair t5 second
  have p6 := liftPair e7 third
  rw [apply_ite g6,apply_ite g7] at p6
  have tx : Tree Δ7 t.slots f' t.reg (.var 5) (F x) 14 :=
    .reg ((rx (by decide)).map F) (sx.map m7).num.arithmetic
  have ty : Tree Δ7 t.slots f' t.reg (.var 6) (F y) 13 :=
    .reg ((ry (by decide)).map F) (sy.map m7).num.arithmetic
  have ta : Tree Δ7 t.slots f' t.reg (.var 7) (F a) 17 :=
    .reg (ra.map F) (sa.map m7).num.arithmetic
  have tb : Tree Δ7 t.slots f' t.reg (.var 8) (F b) 17 :=
    .reg (rb.map F) (sb.map m7).num.arithmetic
  have tz := litTree (st:=t) (ρ:=f') (d:=13) (num t1 nz) p0 (by decide)
  have th := litTree (st:=t) (ρ:=f') (d:=16) (num t2 nh) p2 (by decide)
  have tt : Tree Δ7 t.slots f' t.reg (.lit (tag mul))
      (if mul then g7 (g6 (g5 (g4 w))) else g7 (g6 (g5 (g4 (g3 h))))) 15 := by
    have t₂ := litTree (st:=t) (ρ:=f') (d:=15) (num t2 nh) p2 (by decide)
    have t₃ := litTree (st:=t) (ρ:=f') (d:=15) (num t3 nw) p3 (by decide)
    cases mul
    · exact t₂
    · exact t₃
  have inner := Tree.node (AddSeed.pad (num t4 ni) (by decide)) (AddSeed.pad p4 (by decide)) ty tz
  have args := Tree.node (AddSeed.pad (num t5 nj) (by decide)) (AddSeed.pad p5 (by decide)) tx inner
  have funArgs := Tree.node (AddSeed.pad (num e7 nk) (by decide)) (AddSeed.pad p6 (by decide)) tt args
  have root := Tree.node (AddSeed.pad no (by decide)) (AddSeed.pad outer (by decide)) th funArgs
  have rule := useLaw (a:=F a) (b:=F b) mul (cl (B.map m7).ready.valid)
    p0 p2 p3 p4 p5 p6 outer
  refine Fits.pad ((B.map m7).require (d:=2^237) (by decide : 0 ≤ 1)
    root ta tb ⟨trivial,trivial,(by decide : 5 ≠ 11),(by decide : 6 ≠ 11),trivial⟩
    (by decide : 7 ≠ 11) (by decide : 8 ≠ 11) ?_) (by decide)
  intro Ω e prem
  have use := carry e rule
  rw [renameId] at use
  have ext := Force.comp m7 e
  exact emit mul ((B.map m7).map e) ((rx (by decide)).map F) ((ry (by decide)).map F)
    (ra.map F) (rb.map F) (sx.map ext).num (sy.map ext).num (sa.map ext).num (sb.map ext).num
    (ap use prem)

end Arithmetic

open MatrixEval.Table (tm u)

theorem checkAdd :
    Check (combined rest) (tm 2 (MatrixEval.Table.plus u MatrixEval.Table.v)) (2^242) :=
  Arithmetic.check false (clause (p:=addLaw) List.mem_cons_self)

theorem checkMul :
    Check (combined rest) (tm 3 (MatrixEval.Table.times u MatrixEval.Table.v)) (2^242) :=
  Arithmetic.check true (clause (p:=mulLaw) (.tail _ List.mem_cons_self))

open MatrixEval (equal ltCode exCode allCode)
open MatrixEval.Table (atom binder someChild allChildren one)

/-- The two comparisons and two bounded quantifiers use the same set
as the verified arithmetic operations. -/
theorem checksOf
    (eq : Check (combined rest) (atom (equal (.var 5) (.var 6)) (.var 7)
      (.eq (.var 9) (.var 10))) (2^242))
    (lt : Check (combined rest) (atom (ltCode (.var 5) (.var 6))
      (MatrixEval.Coding.pair (.lit 0) (.var 7)) (.lt (.var 9) (.var 10))) (2^242))
    (some : Check (combined rest) (binder (exCode (.var 5) (.var 6))
      (someChild one) (allChildren (.lit 0))) (2^242))
    (all : Check (combined rest) (binder (allCode (.var 5) (.var 6))
      (allChildren one) (someChild (.lit 0))) (2^242)) :
    CoreChecks (combined rest) :=
  ⟨checkAdd,checkMul,eq,lt,some,all⟩

end Q5Bounds.Frontend.SetProof.Prepared.Comparison.Root.Proof.Rest
end
