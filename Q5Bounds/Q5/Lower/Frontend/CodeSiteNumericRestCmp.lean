import Q5Bounds.Q5.Lower.Frontend.CodeSiteNumericRestCompare

/-! # The two arithmetic comparison rows with one common set of representatives -/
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

namespace Compare
def goal (less : Bool) (code : E) : P :=
  .imp (MatrixEval.Table.f code (.var 7) (.var 8)) (outcomes less)

theorem assemble (less : Bool) (B : Frame Γ good W L l M v c t f)
    (rx : Register t f 5 x) (ry : Register t f 6 y)
    (ra : Register t f 7 a) (rb : Register t f 8 b)
    (nx : AddSeed.Pf Γ (number x) 0) (ny : AddSeed.Pf Γ (number y) 0)
    (na : AddSeed.Pf Γ (number a) 0) (nb : AddSeed.Pf Γ (number b) 0)
    (nw : AddSeed.Pf Γ (number w) 0) (one : AddSeed.Pf Γ (numeralF w 1) 0)
    (ns : AddSeed.Pf Γ (number r) 0) (hs : Tree Γ t.slots f t.reg (stack less) r 16)
    {code : E} (root : Tree Γ t.slots f t.reg code i 17) (safe : Probe.Calc.avoids 11 code)
    (rule : Pf Γ ((entryF 1 W i a b).imp ((kind less).two W x y r b w)) 2200) :
    Fits Γ (t.view f (goal less code)) (2^238) := by
  have ta : Tree Γ t.slots f t.reg (.var 7) a 17 := .reg ra (AddSeed.pad na (by decide))
  have tb : Tree Γ t.slots f t.reg (.var 8) b 17 := .reg rb (AddSeed.pad nb (by decide))
  refine Fits.pad (B.require (d:=2^237) (by decide : 1 ≤ 1) root ta tb safe
    (by decide : 7 ≠ 11) (by decide : 8 ≠ 11) ?_) (by decide)
  intro Ω e prem
  have use := carry e rule
  rw [renameId] at use
  exact emit less (B.map e) rx ry rb
    ((num e nx).enlarge (by decide) le_rfl) ((num e ny).enlarge (by decide) le_rfl)
    (num e ns) ((num e nb).enlarge (by decide) le_rfl)
    (num e nw) (Index.liftNum e one) (hs.map e) (ap use prem)

def eqGuards : List (Guard 11) :=
  [.lit 5 0, .lit 4 1, .lit 3 3, .pair 9 8 2, .pair 5 2 1, .pair 3 1 0]

def ltGuards : List (Guard 24) :=
  [.lit 18 0, .lit 17 1, .lit 16 2, .lit 15 3, .lit 14 10] ++
    orderTree 22 21 18 17 16 15 14 13 12 11 10 9 8 7 6 5 4 3 2 1 ++ [.pair 18 20 0]

theorem useEq {ρ : Fin 11 → Fin n} (ok : Pf Γ (accepts eqLaw (ρ 10)) 2048)
    (data : supplied Γ ρ eqGuards) :
    Pf Γ ((entryF 1 (ρ 10) (ρ 0) (ρ 7) (ρ 6)).imp
      (Kind.eq.two (ρ 10) (ρ 9) (ρ 8) (ρ 7) (ρ 6) (ρ 4))) 2200 := by
  have H := Deriv.specialiseBlock (n:=1) (m:=10) (ρ:=fun _ => ρ 10) (p:=eqBody)
    ok ρ (Fin.cases rfl fun i => i.elim0) (by
      have sm := eqSize
      rw [eqLaw,universalsDepth] at sm
      unfold price K
      omega)
  unfold eqBody at H
  have p := discharge H data
  rw [rename,entryMap,Kind.twoMap] at p
  exact pad p (by decide)

theorem useLt {ρ : Fin 24 → Fin n} (ok : Pf Γ (accepts ltLaw (ρ 23)) 2048)
    (data : supplied Γ ρ ltGuards) :
    Pf Γ ((entryF 1 (ρ 23) (ρ 1) (ρ 20) (ρ 19)).imp
      (Kind.lt.two (ρ 23) (ρ 22) (ρ 21) (ρ 0) (ρ 19) (ρ 17))) 2200 := by
  have H := Deriv.specialiseBlock (n:=1) (m:=23) (ρ:=fun _ => ρ 23) (p:=ltBody)
    ok ρ (Fin.cases rfl fun i => i.elim0) (by
      have sm := ltSize
      rw [ltLaw,universalsDepth] at sm
      unfold price K
      omega)
  unfold ltBody at H
  have p := discharge H data
  rw [rename,entryMap,Kind.twoMap] at p
  exact pad p (by decide)
end Compare

open MatrixEval (equal ltCode exCode allCode)
open MatrixEval.Table (atom binder someChild allChildren one)
open Compare

end Q5Bounds.Frontend.SetProof.Prepared.Comparison.Root.Proof.Rest
end
