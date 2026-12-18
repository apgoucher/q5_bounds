import Q5Bounds.Q5.Lower.Frontend.CodeRowReportAssembleAtoms
import Q5Bounds.Q5.Lower.Frontend.CodeRowReportAssembleCompare
import Q5Bounds.Q5.Lower.Frontend.CodeRowLimitedInvertPair

/-! # Refuting the proposed implication in an MP report

Read the comparison from outside in. The outer pair supplies a context
index, the middle pair has literal tag seven, and the inner pair uses the
antecedent and conclusion registers. At each descent retain the opened
pairs at their actual addresses. The mismatch certificate then applies
in that very extension, with no uniqueness assumption on context indices.
-/
noncomputable section
namespace Q5Bounds.Frontend.SetProof.Row.Rejection.Probe
open Q5Bounds.Q5.Lower
open LaverWA0 VonNeumannArithmetic
open YesMetaZFC.Logic FirstOrder
open CodeInduction
open Source.Forcing.Arithmetic.Test (pairF numeralF)
open Strong (Pf pad)
open SetArithmetic (Slots)
open MatrixEval (Arg E)
open MatrixEval.Coding (pair)
open MatrixEval.Limited (wks top graph)
open Item1SchemaChallenge (sig)
open Item1IntrinsicQuantified (N)
open MP.Witness.Reach (Base)
open MP.Witness (pairMap)
open GraphKit (depth)
open Trail (Stage Fits)
open private Line.rename_num from Q5Bounds.Q5.Lower.Frontend.CodeLineTheory
variable {C : SortContext sig} {n m : Nat} {Γ : List (HF.Formula n)}
  {s : Slots C [] m} {ρ : Nat → Arg C} {f : Fin m → Fin n}
  {x y z p q t i G B A : Fin n} {j : Nat}

namespace Unread

def Reg (s : Slots C [] m) (f : Fin m → Fin n) (ρ : Nat → Arg C)
    (j : Nat) (x : Fin n) : Prop :=
  ∃ k, ρ j = .bvar k ∧ f (s.bound k) = x

theorem Reg.map {l : Nat} (h : Reg s f ρ j x) (g : Fin n → Fin l) :
    Reg s (g ∘ f) ρ j (g x) := by
  obtain ⟨k,u,rfl⟩ := h
  exact ⟨k,u,rfl⟩

theorem Reg.push (h : Reg s f ρ j x) (y : Fin n) :
    Reg s.bind (Fin.cases y f) (wks ρ) j x := by
  obtain ⟨k,u,rfl⟩ := h
  exact ⟨.there k,by rw [wks,u]; rfl,rfl⟩

def Output (s : Slots C [] m) (f : Fin m → Fin n) (ρ : Nat → Arg C)
    (a : E) (z : Fin n) :=
  Calc.test s.bind (Fin.cases z f) (graph (wks ρ) top a)

theorem Reg.read (r : Reg s f ρ j y) (a : Base Γ)
    (h : Pf Γ (Output s f ρ (.var j) x) 0) : Pf Γ (.eq x y) (2^225) := by
  obtain ⟨k,u,v⟩ := r
  exact Calc.openRegister (s:=s) (f:=f) (ρ:=ρ) (x:=x) a j k u v h

private theorem body (a : Base Γ) (rb : Reg s f ρ 12 B) (ra : Reg s f ρ 10 A)
    (bad : MP.Witness.Mismatch.Failure Γ G B A) (eq : Pf Γ (.eq z G) 0)
    (hdr : Pf Γ (pairF i q z) 0) (tag : Pf Γ (numeralF t 7) (2^225))
    (node : Pf Γ (pairF t p q) 0) (parts : Pf Γ (pairF x y p) 0)
    (left : Pf Γ (Output s f ρ (.var 12) x) 0)
    (right : Pf Γ (Output s.bind (Fin.cases x f) (wks ρ) (.var 10) y) 0) :
    Pf Γ .bot (2^229) := by
  have ab := Calc.shiftPair a parts (rb.read a left) ((ra.push x).read a right)
  exact bad.deny (Force.sameContext Γ) i t p q z
    (pad eq (by decide)) (pad hdr (by decide)) (pad tag (by decide))
    (pad node (by decide)) (pad ab (by decide))

private def conclusion : E := pair (E.var 12) (.var 10)
private def marked : E := pair (E.lit 7) conclusion
private def encoded : E := pair (E.var 9) marked

private theorem inner (a : Base Γ) (rb : Reg s f ρ 12 B) (ra : Reg s f ρ 10 A)
    (bad : MP.Witness.Mismatch.Failure Γ G B A) (eq : Pf Γ (.eq z G) 0)
    (hdr : Pf Γ (pairF i q z) 0) (tag : Pf Γ (numeralF t 7) (2^225))
    (node : Pf Γ (pairF t p q) 0) (h : Pf Γ (Output s f ρ conclusion p) 0)
    (sm : depth (Output s f ρ conclusion p) ≤ 2^245) : Pf Γ .bot (2^231) := by
  refine pad (Calc.openPair (s:=s) (f:=f) (ρ:=ρ) (z:=p) (a:=.var 12) (b:=.var 10)
    (d:=2^229) a h sm ?_) (by decide)
  intro l Δ g u x y parts left right _
  have lit := Strong.carry u tag
  rw [Line.rename_num] at lit
  exact body (a.map u) ((rb.map g).push (g p)) ((ra.map g).push (g p)) (bad.map u)
    (Strong.carry u eq) (pairMap u hdr) lit (pairMap u node) parts left right

private theorem middle (a : Base Γ) (rb : Reg s f ρ 12 B) (ra : Reg s f ρ 10 A)
    (bad : MP.Witness.Mismatch.Failure Γ G B A) (eq : Pf Γ (.eq z G) 0)
    (hdr : Pf Γ (pairF i q z) 0) (h : Pf Γ (Output s f ρ marked q) 0)
    (sm : depth (Output s f ρ marked q) ≤ 2^245) : Pf Γ .bot (2^232) := by
  refine pad (Calc.openPair (s:=s) (f:=f) (ρ:=ρ) (z:=q) (a:=.lit 7) (b:=conclusion)
    (d:=2^231) a h sm ?_) (by decide)
  intro l Δ g u t p node left right small
  have tag := Calc.openLiteral (s:=s.bind) (f:=Fin.cases (g q) (g ∘ f)) (ρ:=wks ρ)
    (x:=t) (a.map u) 7 (by decide) left
  exact inner (a.map u) (((rb.map g).push (g q)).push t) (((ra.map g).push (g q)).push t)
    (bad.map u) (Strong.carry u eq) (pairMap u hdr) tag node right small

private theorem outside (a : Base Γ) (rb : Reg s f ρ 12 B) (ra : Reg s f ρ 10 A)
    (bad : MP.Witness.Mismatch.Failure Γ G B A) (eq : Pf Γ (.eq z G) 0)
    (h : Pf Γ (Output s f ρ encoded z) 0)
    (sm : depth (Output s f ρ encoded z) ≤ 2^245) : Pf Γ .bot (2^233) := by
  refine pad (Calc.openPair (s:=s) (f:=f) (ρ:=ρ) (z:=z) (a:=.var 9) (b:=marked)
    (d:=2^232) a h sm ?_) (by decide)
  intro l Δ g u i q hdr _ right small
  exact middle (a.map u) (((rb.map g).push (g z)).push i) (((ra.map g).push (g z)).push i)
    (bad.map u) (Strong.carry u eq) hdr right small

theorem reject {t : Stage C m} (a : Base Γ)
    (rg : Reg t.slots f t.reg 14 G) (rb : Reg t.slots f t.reg 12 B)
    (ra : Reg t.slots f t.reg 10 A) (bad : MP.Witness.Mismatch.Failure Γ G B A) :
    Fits Γ ((t.view f Assembly.implication).imp .bot) (2^237) := by
  intro room
  let H := t.view f (.eq (.var 14) encoded)
  have size : depth H ≤ 2^245 := by
    change depth (.imp H .bot) ≤ 2^245 at room
    rw [depth] at room
    omega
  have u := Force.addContext Γ H
  have no : Pf (H :: Γ) .bot (2^233+2^230) := by
    obtain ⟨k,h,v⟩ := rg
    refine Calc.readTest (s:=t) (f:=f) (a:=encoded) (A:=a.map u) 14 k h v
      (Strong.get List.mem_cons_self) size le_rfl ?_
    intro l Δ g e x z eq right small
    have w := Force.comp u e
    exact outside (a.map w) ((rb.map g).push x) ((ra.map g).push x)
      (bad.map w) eq right small
  exact ((Trail.done no).imp.pad (show 2^233+2^230+2 ≤ 2^237 by decide)) room

end Unread

theorem rejectImplication {L Z X l D M i h k v U A J B p G q : Fin n}
    (a : Base Γ) (_ : AddSeed.Pf Γ (number L) 0) (_ : Limits Γ L U A J B p G q)
    (bad : MP.Witness.Mismatch.Failure Γ G B A) :
    Fits Γ ((Assembly.stage.view (Assembly.slots L Z X l D M i h k v U A J B p G q)
      Assembly.implication).imp .bot) (2^237) := by
  refine Unread.reject (t:=Assembly.stage) (f:=Assembly.slots L Z X l D M i h k v U A J B p G q)
    a ?_ ?_ ?_ bad
  · exact ⟨.there .here,rfl,rfl⟩
  · exact ⟨.there (.there (.there .here)),rfl,rfl⟩
  · exact ⟨.there (.there (.there (.there (.there .here)))),rfl,rfl⟩

end Q5Bounds.Frontend.SetProof.Row.Rejection.Probe
end
