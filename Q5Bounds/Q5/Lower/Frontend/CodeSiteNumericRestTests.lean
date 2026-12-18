import Q5Bounds.Q5.Lower.Frontend.CodeSiteNumericRestCmp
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

open MatrixEval (equal ltCode exCode allCode)
open MatrixEval.Table (atom binder someChild allChildren one)

theorem checkEq :
    Check (combined rest) (atom (equal (.var 5) (.var 6)) (.var 7)
      (.eq (.var 9) (.var 10))) (2^242) := by
  refine guarded (k:=6) (gs:=Compare.eqGuards) (p:=Compare.goal false (equal (.var 5) (.var 6)))
    (by decide) (by decide) (by decide) ?_
  intro n m Γ C t f L l M v c ρ B rx ry ra rb ns S
  have law := Compare.useEq (clause (p:=eqLaw) (.tail _ (.tail _ List.mem_cons_self)) B.ready.valid) S
  change supplied Γ ρ Compare.eqGuards at S
  simp only [Compare.eqGuards,supplied] at S
  obtain ⟨zero,one',three',p₂,p₁,p₀,_⟩ := S
  have tx : Tree Γ t.slots f t.reg (.var 5) (ρ 9) 14 :=
    .reg rx (AddSeed.pad (ns 9 (by decide) (by decide)) (by decide))
  have ty : Tree Γ t.slots f t.reg (.var 6) (ρ 8) 14 :=
    .reg ry (AddSeed.pad (ns 8 (by decide) (by decide)) (by decide))
  have tz := litTree (st:=t) (ρ:=f) (d:=15) (ns 5 (by decide) (by decide)) zero (by decide)
  have tt := litTree (st:=t) (ρ:=f) (d:=16) (ns 3 (by decide) (by decide)) three' (by decide)
  have first := node ns 2 (by decide) p₂ tx ty
  have sec := node ns 1 (by decide) p₁ tz first
  have root := node ns 0 (by decide) p₀ tt sec
  exact Compare.assemble false B rx ry ra rb
    (ns 9 (by decide) (by decide)) (ns 8 (by decide) (by decide))
    (ns 7 (by decide) (by decide)) (ns 6 (by decide) (by decide))
    (ns 4 (by decide) (by decide)) one' (ns 7 (by decide) (by decide))
    (.reg ra (AddSeed.pad (ns 7 (by decide) (by decide)) (by decide)))
    root ⟨trivial,trivial,(by decide : 5 ≠ 11),(by decide : 6 ≠ 11)⟩ law

theorem checkLt :
    Check (combined rest) (atom (ltCode (.var 5) (.var 6))
      (MatrixEval.Coding.pair (.lit 0) (.var 7)) (.lt (.var 9) (.var 10))) (2^242) := by
  refine guarded (k:=19) (gs:=Compare.ltGuards) (p:=Compare.goal true (ltCode (.var 5) (.var 6)))
    (by decide) (by decide) (by decide) ?_
  intro n m Γ C t f L l M v c ρ B rx ry ra rb ns S
  have law := Compare.useLt (clause (p:=ltLaw)
    (.tail _ (.tail _ (.tail _ List.mem_cons_self))) B.ready.valid) S
  change supplied Γ ρ Compare.ltGuards at S
  simp only [Compare.ltGuards,orderTree,List.cons_append,List.nil_append,supplied] at S
  obtain ⟨zero,one',two,three',ten,p13,p12,p11,p10,p9,p8,p7,p6,p5,p4,p3,p2,p1,p0,_⟩ := S
  have tx : Tree Γ t.slots f t.reg (.var 5) (ρ 22) 5 :=
    .reg rx (AddSeed.pad (ns 22 (by decide) (by decide)) (by decide))
  have ty : Tree Γ t.slots f t.reg (.var 6) (ρ 21) 8 :=
    .reg ry (AddSeed.pad (ns 21 (by decide) (by decide)) (by decide))
  have ta : Tree Γ t.slots f t.reg (.var 7) (ρ 20) 15 :=
    .reg ra (AddSeed.pad (ns 20 (by decide) (by decide)) (by decide))
  have tz := litTree (st:=t) (ρ:=f) (d:=0) (ns 18 (by decide) (by decide)) zero (by decide)
  have to' := litTree (st:=t) (ρ:=f) (d:=2) (ns 17 (by decide) (by decide)) one' (by decide)
  have ttwo := litTree (st:=t) (ρ:=f) (d:=3) (ns 16 (by decide) (by decide)) two (by decide)
  have tthree := litTree (st:=t) (ρ:=f) (d:=10) (ns 15 (by decide) (by decide)) three' (by decide)
  have tten := litTree (st:=t) (ρ:=f) (d:=12) (ns 14 (by decide) (by decide)) ten (by decide)
  have th := node ns 13 (by decide) p13 tz tz
  have ti := node ns 12 (by decide) p12 th (tz.raise (by decide : 0 ≤ 1))
  have tj := node ns 11 (by decide) p11 to' ti
  have tk := node ns 10 (by decide) p10 ttwo tj
  have tl := node ns 9 (by decide) p9 tk (tz.raise (by decide : 0 ≤ 4))
  have tm := node ns 8 (by decide) p8 tx tl
  have tp := node ns 7 (by decide) p7 (ttwo.raise (by decide : 3 ≤ 6)) tm
  have tq := node ns 6 (by decide) p6 (ttwo.raise (by decide : 3 ≤ 7)) tp
  have tr := node ns 5 (by decide) p5 tq ty
  have ts := node ns 4 (by decide) p4 (tz.raise (by decide : 0 ≤ 9)) tr
  have tt := node ns 3 (by decide) p3 tthree ts
  have tu := node ns 2 (by decide) p2 (tz.raise (by decide : 0 ≤ 11)) tt
  have tv := node ns 1 (by decide) p1 tten tu
  have stack := node ns 0 (by decide) p0 (tz.raise (by decide : 0 ≤ 15)) ta
  have root : Tree Γ t.slots f t.reg (ltCode (.var 5) (.var 6)) (ρ 1) 17 :=
    tv.raise (by decide)
  exact Compare.assemble true B rx ry ra rb
    (ns 22 (by decide) (by decide)) (ns 21 (by decide) (by decide))
    (ns 20 (by decide) (by decide)) (ns 19 (by decide) (by decide))
    (ns 17 (by decide) (by decide)) one' (ns 0 (by decide) (by decide))
    stack root
    ⟨trivial,trivial,trivial,trivial,
      ⟨trivial,trivial,(by decide : 5 ≠ 11),⟨trivial,trivial,⟨⟨trivial,trivial⟩,trivial⟩⟩,trivial⟩,
      (by decide : 6 ≠ 11)⟩ law

theorem checksOfBinders
    (some : Check (combined rest) (binder (exCode (.var 5) (.var 6))
      (someChild one) (allChildren (.lit 0))) (2^242))
    (all : Check (combined rest) (binder (allCode (.var 5) (.var 6))
      (allChildren one) (someChild (.lit 0))) (2^242)) :
    CoreChecks (combined rest) :=
  checksOf checkEq checkLt some all

end Q5Bounds.Frontend.SetProof.Prepared.Comparison.Root.Proof.Rest
end
