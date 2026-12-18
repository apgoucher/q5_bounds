import Q5Bounds.Q5.Lower.Frontend.CodeSiteComparisonBit
import Q5Bounds.Q5.Lower.Frontend.CodeSiteComparisonRow

/-! # Arithmetic guards and the consequences of the two root tests

In each table the row address and corresponding modulus are fixed ahead
of the search. A rule-closed table in range must pay the exact divisor
at that address, since skipping it activates a rejection test.
-/
noncomputable section
namespace Q5Bounds.Frontend.SetProof.Prepared.Comparison
open Q5Bounds.Q5.Lower
open LaverWA0 VonNeumannArithmetic
open CodeInduction
open SetArithmetic (rename three)
open GraphKit (depth depth_rename)
open MatrixEval (P E)
open MatrixEval.Coding (pair)
open MatrixEval.Table (testTerms testFormulas one row)
open Source.Forcing.Arithmetic.Test (pairF numeralF)
open Row.MP.Witness.Reach (Base)
open Row.Rejection.Trail (Stage Fits Small initial start done)
open Row.Rejection.Probe.Calc (Tree)
open Strong (Pf pad carry ap get)
open private Line.rename_comp from Q5Bounds.Q5.Lower.Frontend.CodeLineTheory
variable {n m d : Nat} {Γ : List (HF.Formula n)} {Δ : List (HF.Formula m)}
  {g : Fin n → Fin m} {X x r y w L l c M Z a i h b T D U v s j B : Fin n}

namespace Index
open MatrixEval.RejectRoot.Numeric (rules)
open Row.Rejection.Probe
open Row.Rejection.Probe.Logic.Special
open Row.MP.Witness.Reach.Pure (Mod Div)

variable {σ : Fin 6 → Fin n} {G : HF.Formula 1}
    {ν z p u R o t Y a' I J : Fin n}

theorem forcedValid (C : Input Γ G σ x z p u a ν)
    (nw : Pf Γ (number w) 512) (nL : Pf Γ (number L) 512)
    (sx : Small Γ L x (2^230)) (sr : Small Γ L (σ 5) (2^230))
    (room : Room Γ L R l c M)
    (nr : AddSeed.Pf Γ (number R) 512) (no : AddSeed.Pf Γ (number o) 512)
    (ni : AddSeed.Pf Γ (number I) 512)
    (one : AddSeed.Pf Γ (numeralF o 1) 24) (zero : AddSeed.Pf Γ (numeralF z 0) 0)
    (plusOne : AddSeed.Pf Γ (plus o x I) 48) (high : AddSeed.Pf Γ (.mem I R) 48)
    (sc : AddSeed.Pf Γ (successor v c) 0)
    (addr : Alignment.Address Γ 1 i o z x h r Y) (md : Mod Γ M i t a' B)
    (test : Fits Γ (tested.view (index (σ 1) x (σ 5) w L R l c M) rules) d) :
    Pf Γ (Div B v) (max d (2^232)+1042) := by
  let S := Tree Γ tested.slots (index (σ 1) x (σ 5) w L R l c M) tested.reg
  have vo : S (.lit 1) o 0 := .lit no (by decide) one
  have vx : S (.var 9) x 0 :=
    .reg ⟨.there (.there (.there (.there (.there .here)))),rfl,rfl⟩ C.nx.arithmetic
  have vr : S (.var 14) R 0 := .reg ⟨.there (.there (.there .here)),rfl,rfl⟩ nr
  have sum := Tree.add ni plusOne vo vx
  have wide := Tree.checkLess (t:=tested) C.book.basis sum vr high (by decide) (by decide)
  have out := validity C nw nL sx sr room wide test
  exact pad (validDiv C.book.basis sc addr md (one.enlarge (by decide) le_rfl)
    (zero.enlarge (by decide) (by decide)) out) (by omega)

theorem forcedMatch (C : Input Γ G σ x z p u a ν)
    (zero : AddSeed.Pf Γ (numeralF z 0) 0)
    (tree : Logic.Read Γ b b b b (Root.shell .x) a)
    (nw : Pf Γ (number w) 512) (nL : Pf Γ (number L) 512)
    (sx : Small Γ L x (2^230)) (sb : Small Γ L b (2^230)) (su : Small Γ L u (2^230))
    (room : Room Γ L R l c M)
    (no : AddSeed.Pf Γ (number o) 512)
    (one : AddSeed.Pf Γ (numeralF o 1) 24) (high : AddSeed.Pf Γ (.mem o R) 48)
    (span : Counter.Span Γ R z I J x b)
    (sc : AddSeed.Pf Γ (successor v c) 0)
    (addr : Alignment.Address Γ 1 i z x b h r Y) (md : Mod Γ M i t a' B)
    (test : Fits Γ (matched.view (link (σ 1) x b u w L R l c M) compat) d) :
    Pf Γ (Div B v) (max d (2^232)+1042) := by
  let S := Tree Γ matched.slots (link (σ 1) x b u w L R l c M) matched.reg
  have vo : S (.lit 1) o 0 := .lit no (by decide) one
  have vz : S (.lit 0) z 0 := .lit span.nz (by decide) span.zero
  have vx : S (.var 9) x 0 :=
    .reg ⟨.there (.there (.there (.there (.there (.there .here))))),rfl,rfl⟩ span.nx
  have vb : S (.var 10) b 1 :=
    .reg ⟨.there (.there (.there (.there (.there .here)))),rfl,rfl⟩ span.ny
  have vr : S (.var 14) R 0 := .reg ⟨.there (.there (.there .here)),rfl,rfl⟩ span.nr
  have sum := Tree.add span.na span.last (Tree.add span.ni span.first vz vx) vb
  have wide := Tree.checkLess (t:=matched) C.book.basis sum vr span.hit (by decide) (by decide)
  have allowed := Tree.checkLess (t:=matched) C.book.basis vo vr high (by decide) (by decide)
  have out := agreement C zero tree nw nL sx sb su room allowed wide test
  exact pad (matchDiv C.book.basis sc addr md (zero.enlarge (by decide) (by decide)) out)
    (by omega)

end Index

end Q5Bounds.Frontend.SetProof.Prepared.Comparison
end
