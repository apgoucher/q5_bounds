import Q5Bounds.Q5.Lower.Frontend.CodeSiteTagCost
import Q5Bounds.Q5.Lower.Frontend.CodeRowTesterReady

/-! # Arbitrarily large tests for the theory branch

A proof row ordinarily excludes tag 27 while using the finished book.
Here the scanner instead receives the decoded fields of the active line
directly, before the theory law has been established. -/
noncomputable section
namespace Q5Bounds.Frontend.SetProof.Prepared.Tag
open Q5Bounds.Q5.Lower
open LaverWA0 VonNeumannArithmetic
open CodeInduction
open Row.Rejection
open Row.MP.Witness.Reach (Base)
open SetArithmetic (rename)
open GraphKit (depth depth_rename)
open Strong (Pf pad carry ap get)
open MatrixEval.RejectPath
open private Line.rename_comp from Q5Bounds.Q5.Lower.Frontend.CodeLineTheory
open private Row.Rejection.Probe.TestLaw.failure from Q5Bounds.Q5.Lower.Frontend.CodeRowTesterIntro
variable {n m d : Nat} {Γ : List (HF.Formula n)} {Δ : List (HF.Formula m)}
  {f : Fin 17 → Fin n} {g : Fin n → Fin m} {z : Fin n}

private theorem up : Expand (report TheoryCode.bad) MatrixEval.reject 28 := by
  have first : Expand (report TheoryCode.bad) Unary.full 2 :=
    Expand.right Unary.combined (report TheoryCode.bad)
  have next : Expand Unary.full MatrixEval.RejectRoot.Numeric.combined 13 :=
    Expand.left Unary.full MatrixEval.RejectRoot.Numeric.bad
  exact (first.chain next).chain
    (Expand.left MatrixEval.RejectRoot.Numeric.combined MatrixEval.compareRoot)

abbrev LineAt (Γ : List (HF.Formula n)) (f : Fin 17 → Fin n) :=
  Probe.LineData Γ (f 12) (f 16) (f 7) (f 11) (f 6) (f 5) (f 4)

private theorem conflict (A : Base Γ) (a : LineAt Γ f)
    (no : Pf Γ ((Row.Recognize.rejectAt (f 12)).imp .bot) 24)
    (nz : AddSeed.Pf Γ (number z) 0)
    (fail : Probe.FailureAbove TheoryCode.bad Γ f z) :
    Pf Γ .bot (2^242) := by
  have hit := Trail.searchAbove
    (Trail.comparisonsLifted Flag.arithmetic Trail.comparisons) fits A a nz
    (fun ext L Z l D M lim sz => fail ext L Z l D M lim (a.map ext) sz)
  have promote := up.search.reindex (fun _ => f 12)
  have report := promote.use hit (by rw [depth_rename]; exact searchSmall)
  exact pad (ap no report) (by decide)

theorem scan (A : Base Γ) (a : LineAt Γ f)
    (no : Pf Γ ((Row.Recognize.rejectAt (f 12)).imp .bot) 24) :
    Pf Γ (Probe.TestLaw.law TheoryCode.bad f) (2^242+1000) := by
  let t := number (0 : Fin (n+1))
  let Δ := t :: Γ.map (rename Fin.succ)
  let b := Probe.TestLaw.statement TheoryCode.bad (Fin.succ ∘ f) 0
  let N := b.imp .bot
  have i : Force.extend Fin.succ Γ (N :: Δ) :=
    fun _ h => .tail _ (.tail _ (List.mem_map_of_mem h))
  have m : AddSeed.Pf (N :: Δ) (number 0) 0 := AddSeed.get (.tail _ List.mem_cons_self)
  have y := carry i no
  rw [Row.Recognize.rejectAt,rename,Line.rename_comp,rename] at y
  have r := conflict (f:=Fin.succ ∘ f) (A.map i) (a.map i) y m
    (Row.Rejection.Probe.TestLaw.failure fits (get (p:=N) List.mem_cons_self))
  have s : depth b ≤ 2^101 := Probe.TestLaw.statementDepth fits
  have u : depth t ≤ 1000 := (DecoderLookup.numberDepth ..).le.trans (by decide)
  apply r.impI.classical.impI.allI.enlarge
  · simp only [price,depth,N]
    unfold Strong.K
    omega
  · decide

end Q5Bounds.Frontend.SetProof.Prepared.Tag
end
