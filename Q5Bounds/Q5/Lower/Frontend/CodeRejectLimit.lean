import Q5Bounds.Q5.Lower.Frontend.CodeRoot
import Q5Bounds.Q5.Lower.Frontend.CodeRejectBranch
import Q5Bounds.Q5.Lower.Frontend.CodePositiveNames

/-! # A single numerical representative for the rejection limit

Opening the certificate at a fresh numerical variable gives the query
with that variable as its limit and the original input in both remaining
positions. The unused raw answer needs no numerical representative. -/
noncomputable section
namespace Q5Bounds.Frontend.SetProof.Rejection
open Q5Bounds.Q5.Lower
open LaverWA0 YesMetaZFC.Logic FirstOrder
open CutoffCompactness ScopeCalculus MoveLive
open CodeInduction CodeInduction.ForcedFinish CodeInduction.ForcedFinish.Link
open Source.Forcing.Realize.Critical
open Source (Deduction)
open Line (read)
open SetArithmetic (three)

open Proof
open private Q5Bounds.Frontend.Uniform.atOutput from Q5Bounds.Q5.Lower.Frontend.Uniform
open private Root.under from Q5Bounds.Q5.Lower.Frontend.CodeRootInput
open private Accept.price from Q5Bounds.Q5.Lower.Frontend.CodeLinkAcceptReject
open private Positive.tokenRank from Q5Bounds.Q5.Lower.Frontend.CodePositiveNames

def opened := Positive.bind reduced .here

def query : Form (.num :: Accept.scope) :=
  Root.queried (number .here) (number (.there input)) MatrixEval.reject

private theorem direct (t : Uniform.Table) :
    ((Q5Bounds.Frontend.Uniform.atOutput (Uniform.atInput t) Uniform.input).substituteFree
      (VariableSubstitution.weakenBound (σ := language) Kind.num Accept.σ)).openBoundTop (σ:=language) Kind.num =
    t.substituteMapped (Root.inputs (number .here) (number (.there input)))
      VariableSubstitution.empty := by
  simp only [Q5Bounds.Frontend.Uniform.atOutput,Uniform.atInput,Formula.substituteFree,
    Formula.openBoundTop,Formula.substitute,Substitution.free_map]
  erw [Formula.substituteMapped_comp,Formula.substituteMapped_comp,Formula.substituteMapped_comp]
  erw [Root.under]
  congr 1
  funext i v
  cases v with
  | here => rfl
  | there i =>
    cases i with
    | here => rfl
    | there j =>
      cases j with
      | here => rfl
      | there i => cases i

theorem shape : query.existsFreeTop (σ:=language) Kind.num = Accept.certificate := by
  have e : (CodeChecks.searchIn MatrixEval.reject Accept.σ).openBoundTop (σ:=language) Kind.num = query :=
    direct (Uniform.table MatrixEval.reject)
  rw [← e,Formula.existsFreeTop_openBoundTop]
  rfl

private theorem select {F : Ctx} {Γ : Assumptions F} {k d e : Nat}
    {u : Variable F Kind.raw} {p : Form (.num :: F)} (room : 64 ≤ k) (rank : formulaRank p ≤ 43)
    (h : Deduction Γ (Positive.represents u) k d) (b : Deduction (Positive.bind Γ u) p k e) :
    Deduction Γ (p.existsFreeTop Kind.num) k (max d (e+4)+1) := by
  obtain ⟨t,r,a⟩ := b
  have w : Deduction (Positive.bind Γ u)
      ((p.existsFreeTop Kind.num : Form F).weakenFree Kind.num) k (e+1) :=
    ⟨t.exIHere,by rw [rank_exIHere]; change max _ (max 0 _ + 2) ≤ _; omega,
      by rw [height_exIHere]; omega⟩
  apply (Deduction.exE (b:=Positive.token u) (q:=p.existsFreeTop Kind.num) h w).enlarge _ le_rfl
  have m := Positive.tokenRank u
  rw [formulaRank_ex]
  change max k (max k (max _ (max 0 _ + 1) + 4)) ≤ k
  omega

theorem assemble
    (h : Deduction Accept.branch (Positive.represents .here) (2^254) (2^254-10))
    (test : Deduction opened query (2^254) (2^254-10)) :
    Deduction Accept.branch Accept.certificate (2^254) (2^254-4) := by
  have rank := Accept.price
  rw [← shape,formulaRank,formulaRank_ex] at rank
  have small : formulaRank query ≤ 43 := by omega
  rw [branch_eq] at h
  apply reject
  rw [← shape]
  exact (select (by decide) small h test).enlarge le_rfl (by decide)

end Q5Bounds.Frontend.SetProof.Rejection
end
