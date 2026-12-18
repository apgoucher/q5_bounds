import Q5Bounds.Q5.Lower.Frontend.CodeSiteNumericBinderIssue

/-! # Constructing the two quantified rows from the shared numerical table

The guarded computation creates the code of the variable, its comparison
with the bound, and the signed connective. Both computations use the same
layout. The existential case reuses the tag 10 for the outer quantifier,
so its rule drops one unused slot from this layout.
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
open private Line.rename_ex Line.rename_and Line.rename_plus Line.rename_prod
  Line.rename_num Line.rename_pair from Q5Bounds.Q5.Lower.Frontend.CodeLineTheory
open private renameId from Q5Bounds.Q5.Lower.Frontend.CodeSetBlock
variable {n m : Nat} {Γ : List (HF.Formula n)} {C : SortContext sig}
    {t : Stage C m} {f : Fin m → Fin n} {good : HF.Formula 1}
    {W L l M v c a b x y z h r w i j : Fin n}

open MatrixEval (exCode allCode)
open MatrixEval.Table (binder someChild allChildren one)
open MatrixEval.Coding (pair)

namespace Quantifier

def link (every : Bool) : Fin 11 := if every then 7 else 5
def outer (every : Bool) : Fin 30 := if every then 19 else 18
def tag (every : Bool) : Nat := if every then 9 else 10

def guards (every : Bool) : List (Guard 30) :=
  [.lit 24 0, .lit 23 1, .lit 22 2, .lit 21 3, .lit 20 (link every), .lit 19 9, .lit 18 10,
    .pair 24 23 17] ++ orderTree 17 28 24 23 22 21 18 16 15 14 13 12 11 10 9 8 7 6 5 4 ++
    [.pair 4 27 3, .pair 20 3 2, .pair 24 2 1, .pair (outer every) 1 0]

private def dropSlot (ρ : Fin 30 → Fin n) (i : Fin 29) :=
  if i.val < 19 then ρ i.castSucc else ρ i.succ

private def someGuards : List (Guard 29) :=
  [.lit 23 0, .lit 22 1, .lit 21 2, .lit 20 3, .lit 19 5, .lit 18 10, .pair 23 22 17] ++
    orderTree 17 27 23 22 21 20 18 16 15 14 13 12 11 10 9 8 7 6 5 4 ++
    [.pair 4 26 3, .pair 19 3 2, .pair 23 2 1, .pair 18 1 0]

private theorem specialise {m : Nat} (every : Bool) (gs : List (Guard (1+m)))
    (u x y a b z w i : Fin (1+m)) (ρ : Fin (1+m) → Fin n)
    (old : ∀ j, ρ (shiftSlots 1 m j) = W) (small : gs.length + m ≤ 54)
    (s : depth (universals 1 m (guard gs
      ((entryF 1 u i a b).imp (bindResult every u x y a b z w)))) ≤ 282)
    (ok : Pf Γ (accepts (universals 1 m (guard gs
      ((entryF 1 u i a b).imp (bindResult every u x y a b z w)))) W) 2048)
    (data : supplied Γ ρ gs) :
    Pf Γ ((entryF 1 (ρ u) (ρ i) (ρ a) (ρ b)).imp
      (bindResult every (ρ u) (ρ x) (ρ y) (ρ a) (ρ b) (ρ z) (ρ w))) 2200 := by
  have H := Deriv.specialiseBlock (n:=1) (m:=m) (ρ:=fun _ => W)
    (p:=guard gs ((entryF 1 u i a b).imp (bindResult every u x y a b z w)))
    ok ρ old (by
      rw [universalsDepth] at s
      unfold price K
      omega)
  have p := discharge H data
  rw [rename,entryMap,bindMap] at p
  exact pad p (by omega)

private theorem useSome {ρ : Fin 30 → Fin n} (ok : Pf Γ (accepts someLaw (ρ 29)) 2048)
    (data : supplied Γ ρ (guards false)) :
    Pf Γ ((entryF 1 (ρ 29) (ρ 0) (ρ 26) (ρ 25)).imp
      (bindResult false (ρ 29) (ρ 28) (ρ 27) (ρ 26) (ρ 25) (ρ 24) (ρ 23))) 2200 := by
  have needed : supplied Γ (dropSlot ρ) someGuards := by
    simp only [guards,List.cons_append,supplied] at data
    obtain ⟨a,b,c,d,e,_,r⟩ := data
    exact ⟨a,b,c,d,e,r⟩
  exact specialise (m:=28) false someGuards 28 27 26 25 24 23 22 0
    (dropSlot ρ) (Fin.cases rfl fun i => i.elim0) (by decide) someSize ok needed

private theorem useAll {ρ : Fin 30 → Fin n} (ok : Pf Γ (accepts allLaw (ρ 29)) 2048)
    (data : supplied Γ ρ (guards true)) :
    Pf Γ ((entryF 1 (ρ 29) (ρ 0) (ρ 26) (ρ 25)).imp
      (bindResult true (ρ 29) (ρ 28) (ρ 27) (ρ 26) (ρ 25) (ρ 24) (ρ 23))) 2200 :=
  specialise (m:=29) true (guards true) 29 28 27 26 25 24 23 0
    ρ (Fin.cases rfl fun i => i.elim0) (by decide) allSize ok data

private theorem read {ρ : Fin 30 → Fin n} (every : Bool)
    (B : Frame Γ (combined rest) (ρ 29) L l M v c t f)
    (data : supplied Γ ρ (guards every)) :
    Pf Γ ((entryF 1 (ρ 29) (ρ 0) (ρ 26) (ρ 25)).imp
      (bindResult every (ρ 29) (ρ 28) (ρ 27) (ρ 26) (ρ 25) (ρ 24) (ρ 23))) 2200 := by
  cases every
  · exact useSome (clause (p:=someLaw) (.tail _ (.tail _ (.tail _ (.tail _
      List.mem_cons_self)))) B.ready.valid) data
  · exact useAll (clause (p:=allLaw) (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
      List.mem_cons_self))))) B.ready.valid) data

def code (every : Bool) : E :=
  MatrixEval.quant (tag every) (MatrixEval.op (link every).val
    (MatrixEval.ltCode (MatrixEval.bvar (.lit 1)) (.var 5)) (.var 6))

theorem checked (emit : EmitBinder) (every : Bool) :
    Check (combined rest) (MatrixEval.Table.two (Quantifier.goal every (code every))) (2^242) := by
  refine guarded (k:=25) (gs:=guards every) (by cases every <;> decide) (by rfl) (by decide) ?_
  intro n m Γ C t f L l M v c ρ B rx ry ra rb ns S
  have law := read every B S
  change supplied Γ ρ (guards every) at S
  simp only [guards,orderTree,List.cons_append,List.nil_append,supplied] at S
  obtain ⟨zero,one',two,three',op',nine,ten,p17,p16,p15,p14,p13,p12,p11,p10,p9,p8,
    p7,p6,p5,p4,p3,p2,p1,p0,_⟩ := S
  have tx : Tree Γ t.slots f t.reg (.var 5) (ρ 28) 8 :=
    .reg rx (AddSeed.pad (ns 28 (by decide) (by decide)) (by decide))
  have ty : Tree Γ t.slots f t.reg (.var 6) (ρ 27) 13 :=
    .reg ry (AddSeed.pad (ns 27 (by decide) (by decide)) (by decide))
  have tz := litTree (st:=t) (ρ:=f) (d:=0) (ns 24 (by decide) (by decide)) zero (by decide)
  have to' := litTree (st:=t) (ρ:=f) (d:=2) (ns 23 (by decide) (by decide)) one' (by decide)
  have ttwo := litTree (st:=t) (ρ:=f) (d:=3) (ns 22 (by decide) (by decide)) two (by decide)
  have tthree := litTree (st:=t) (ρ:=f) (d:=10) (ns 21 (by decide) (by decide)) three' (by decide)
  have tten := litTree (st:=t) (ρ:=f) (d:=12) (ns 18 (by decide) (by decide)) ten (by decide)
  have top' := litTree (st:=t) (ρ:=f) (d:=14) (ns 20 (by decide) (by decide)) op'
    (show (link every).val ≤ 31 by omega)
  have outerTag : Tree Γ t.slots f t.reg (.lit (tag every)) (ρ (outer every)) 16 := by
    have tn := litTree (st:=t) (ρ:=f) (d:=16) (ns 19 (by decide) (by decide)) nine (by decide)
    cases every
    · exact tten.raise (by decide)
    · exact tn
  have tb := node ns 17 (by decide) p17 (tz.raise (by decide : 0 ≤ 2)) to'
  have th := node ns 16 (by decide) p16 tz tz
  have ti := node ns 15 (by decide) p15 th (tz.raise (by decide : 0 ≤ 1))
  have tj := node ns 14 (by decide) p14 to' ti
  have tk := node ns 13 (by decide) p13 ttwo tj
  have tl := node ns 12 (by decide) p12 tk (tz.raise (by decide : 0 ≤ 4))
  have tm := node ns 11 (by decide) p11 (tb.raise (by decide : 3 ≤ 5)) tl
  have tp := node ns 10 (by decide) p10 (ttwo.raise (by decide : 3 ≤ 6)) tm
  have tq := node ns 9 (by decide) p9 (ttwo.raise (by decide : 3 ≤ 7)) tp
  have tr := node ns 8 (by decide) p8 tq tx
  have ts := node ns 7 (by decide) p7 (tz.raise (by decide : 0 ≤ 9)) tr
  have tt := node ns 6 (by decide) p6 tthree ts
  have tu := node ns 5 (by decide) p5 (tz.raise (by decide : 0 ≤ 11)) tt
  have tv := node ns 4 (by decide) p4 tten tu
  have pair' := node ns 3 (by decide) p3 tv ty
  have op := node ns 2 (by decide) p2 top' pair'
  have arg := node ns 1 (by decide) p1 (tz.raise (by decide : 0 ≤ 15)) op
  have root := node ns 0 (by decide) p0 outerTag arg
  have safe : Probe.Calc.avoids 11 (code every) := by
    exact ⟨trivial,trivial,trivial,⟨trivial,trivial,trivial,trivial,
      ⟨trivial,trivial,⟨trivial,trivial⟩,⟨trivial,trivial,⟨trivial,trivial⟩,trivial⟩,trivial⟩,
      (by decide : 5 ≠ 11)⟩,(by decide : 6 ≠ 11)⟩
  exact issue emit every B rx ry ra rb
    (ns 28 (by decide) (by decide)) (ns 27 (by decide) (by decide))
    (ns 26 (by decide) (by decide)) (ns 25 (by decide) (by decide))
    (ns 24 (by decide) (by decide)) zero (ns 23 (by decide) (by decide)) one'
    root safe law

end Quantifier

theorem coreChecks (emit : EmitBinder) : CoreChecks (combined rest) :=
  checksOfBinders (Quantifier.checked emit false) (Quantifier.checked emit true)

end Q5Bounds.Frontend.SetProof.Prepared.Comparison.Root.Proof.Rest
end
