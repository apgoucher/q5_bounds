import Q5Bounds.Q5.Lower.Frontend.CodeRowTesterUse
import Q5Bounds.Q5.Lower.Frontend.CodeRowTesterIntro
import Q5Bounds.Q5.Lower.Frontend.CodeRowFlagReadProduct
import Q5Bounds.Q5.Lower.Frontend.CodeRowFlagWrite
import Q5Bounds.Q5.Lower.Frontend.CodeRowFlagValueTest

/-! # A single cut pays for the comparison table selected later -/
noncomputable section
namespace Q5Bounds.Frontend.SetProof.Row.Rejection
/-- Both directions of the index and product comparisons are internal
derivations. The quotient is the witness already in the search register. -/
theorem Flag.arithmetic : Flag.Arithmetic :=
  Flag.ofExpressions (@Flag.indexCompare) (fun A r ra rD rM rq na nD nM nq =>
    ⟨Flag.writeProduct A r ra rD rM rq na nD nM nq, Flag.readProduct A r ra rD rM rq⟩)

end Q5Bounds.Frontend.SetProof.Row.Rejection

namespace Q5Bounds.Frontend.SetProof.Row.Rejection.Probe.TestLaw
open Q5Bounds.Q5.Lower
open LaverWA0
open MatrixEval (P)
open MatrixEval.RejectPath
open Strong (Pf get)
open GraphKit (depth)
open private upUnary localUnary localInstance from Q5Bounds.Q5.Lower.Frontend.CodeRowTransferReport
variable {n m d : Nat} {p : P} {Γ : List (HF.Formula n)}
  {f : Fin 17 → Fin n} {z L Z l D M : Fin n}

theorem install {r : Nat} {q : HF.Formula n} (loc : Trail.Local p)
    (path : Expand (report p) MatrixEval.reject r) (dh : r ≤ 2^230)
    (hf : Force.extend f seeded Γ) (size : depth q ≤ 2^245)
    (use : ∀ Δ, Force.extend id Γ Δ → Tester p Δ f → Pf Δ q d) :
    Pf Γ q (max (2^242+1000) d+3) := by
  have a := TestLaw.intro Flag.arithmetic loc path dh hf
  have i := Force.addContext Γ (law p f)
  have h : Force.extend f seeded (law p f :: Γ) := fun a e => .tail _ (hf a e)
  have b := use _ i (tester loc h (get List.mem_cons_self))
  apply (a.cut b).enlarge _ (by omega)
  have u := lawDepth (f:=f) loc
  simp only [Strong.K,price,depth]
  omega

theorem withInstance (hf : Force.extend f seeded Γ)
    (use : ∀ Δ, Force.extend id Γ Δ → Tester Inst.bad Δ f → Pf Δ .bot (2^242)) :
    Pf Γ .bot (2^242+1010) :=
  Strong.pad (install localInstance (((Expand.right MatrixEval.RejectChecks.plain
      (report Inst.bad)).chain (Expand.left Inst.combined (report Unary.bad))).chain upUnary)
    (by decide) hf (of_decide_eq_true rfl) use) (by decide)

theorem withUnary {q : HF.Formula n} (hf : Force.extend f seeded Γ) (size : depth q ≤ 2^245)
    (use : ∀ Δ, Force.extend id Γ Δ → Tester Unary.bad Δ f → Pf Δ q d) :
    Pf Γ q (max (2^242+1000) d+3) :=
  install localUnary ((Expand.right Inst.combined (report Unary.bad)).chain upUnary)
    (by decide) hf size use

end Q5Bounds.Frontend.SetProof.Row.Rejection.Probe.TestLaw
end
