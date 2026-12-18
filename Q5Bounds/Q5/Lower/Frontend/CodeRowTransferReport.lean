import Q5Bounds.Q5.Lower.Frontend.CodeRowUnaryRefute
import Q5Bounds.Q5.Lower.Frontend.CodeRowTrailScanner

/-! # Testing a proposed substitution or unary transfer table

The two extra reports are alternatives at the outer level of rejection.
Their table code z can be chosen after the current assignment is opened.
The path scanner then chooses its limit above z as well as the fields
of the line. No fixed maximum on table codes is imposed.
-/
noncomputable section
namespace Q5Bounds.Frontend.SetProof.Row.Rejection.Probe
open Q5Bounds.Q5.Lower
open LaverWA0 VonNeumannArithmetic
open CodeInduction
open Source.Forcing.Arithmetic.Test.Definable (pairAt reach)
open SetArithmetic (rename)
open GraphKit (depth_rename)
open Strong (Pf ap get extra pad carry)
open MatrixEval.RejectPath
open private Line.rename_number Line.rename_comp
  from Q5Bounds.Q5.Lower.Frontend.CodeLineTheory

open private observed observations scanLine from Q5Bounds.Q5.Lower.Frontend.CodeRowUnaryRefute
open private Line.ScreenDepth.cost_eq from Q5Bounds.Q5.Lower.Frontend.CodeScreenedDepth
variable {n : Nat} {Γ : List (HF.Formula n)} {f : Fin 17 → Fin n} {z : Fin n}
    {p : MatrixEval.P} {d : Nat}

def FailureAbove (p : MatrixEval.P) (Γ : List (HF.Formula n)) (f : Fin 17 → Fin n) (z : Fin n) :=
  ∀ {m : Nat} {Δ : List (HF.Formula m)} {g : Fin n → Fin m},
    Force.extend g Γ Δ → ∀ L Z l D M,
    Bounded Δ L (g (f 12)) (g (f 11)) (g (f 6)) (g (f 5)) (g (f 4)) →
    LineData Δ (g (f 12)) (g (f 16)) (g (f 7)) (g (f 11)) (g (f 6)) (g (f 5)) (g (f 4)) →
    AddSeed.Pf Δ (.mem (g z) L) 0 →
    Pf Δ (bad p L Z (g (f 12)) l D M (g (f 11)) (g (f 6)) (g (f 5)) (g (f 4))) (2^239)

theorem contradictAbove (ar : Flag.Arithmetic) (loc : Trail.Local p)
    (path : Expand (report p) MatrixEval.reject d) (dh : d ≤ 2^230)
    (hf : Force.extend f seeded Γ) (nz : AddSeed.Pf Γ (number z) 0)
    (fail : FailureAbove p Γ f z) : Pf Γ .bot (2^242) := by
  let row := observed.map (rename f) ++ Γ
  have old : Force.extend id Γ row :=
    fun p hp => List.mem_append_right _ (Force.sameContext Γ p hp)
  have data : Force.extend f observed row :=
    fun _ hp => List.mem_append_left _ (List.mem_map_of_mem hp)
  have hit := Trail.searchAbove (p:=p) (Trail.comparisonsLifted ar Trail.comparisons)
    loc ((lookupBase.map hf).map old) (scanLine.map data) (DecoderArithmetic.Values.num old nz)
    (by
      intro m Δ g e L Z l D M b sz
      exact fail (Force.comp old e) L Z l D M b ((scanLine.map data).map e) sz)
  have ready : ∀ p ∈ row, Pf Γ p 288 := by
    intro p hp
    rcases List.mem_append.mp hp with u | u
    · obtain ⟨q,v,rfl⟩ := List.mem_map.mp u
      exact carry hf (observations _ v)
    exact get u
  have promote := path.search.reindex (fun _ => f 12)
  have report := promote.use (hit.supplyAll le_rfl ready)
    (by rw [depth_rename]; exact Rejection.searchSmall)
  have deny : Pf seeded ((Recognize.rejectAt 12).imp .bot) 24 :=
    extra _ (Recognize.noReject (rowOf lookupLaws))
  have h := carry hf deny
  rw [Recognize.rejectAt,rename,rename,Line.rename_comp] at h
  exact pad (ap h report) (by omega)

private theorem upUnary : Expand Unary.combined MatrixEval.reject 39 :=
  ((Expand.left Unary.combined (report TheoryCode.bad)).chain
    (Expand.left Unary.full MatrixEval.RejectRoot.Numeric.bad)).chain
    (Expand.left MatrixEval.RejectRoot.Numeric.combined MatrixEval.compareRoot)

private theorem localUnary : Trail.Local Unary.bad := by
  unfold Trail.Local
  rw [Line.ScreenDepth.cost_eq]
  decide +kernel

private theorem localInstance : Trail.Local Inst.bad := by
  unfold Trail.Local
  rw [Line.ScreenDepth.cost_eq]
  decide +kernel

theorem contradictUnaryTransfer (ar : Flag.Arithmetic) (hf : Force.extend f seeded Γ)
    (nz : AddSeed.Pf Γ (number z) 0) (fail : FailureAbove Unary.bad Γ f z) :
    Pf Γ .bot (2^242) :=
  contradictAbove ar localUnary ((Expand.right Inst.combined (report Unary.bad)).chain upUnary)
    (by decide) hf nz fail

theorem contradictInstance (ar : Flag.Arithmetic) (hf : Force.extend f seeded Γ)
    (nz : AddSeed.Pf Γ (number z) 0) (fail : FailureAbove Inst.bad Γ f z) :
    Pf Γ .bot (2^242) :=
  contradictAbove ar localInstance (((Expand.right MatrixEval.RejectChecks.plain (report Inst.bad)).chain
    (Expand.left Inst.combined (report Unary.bad))).chain upUnary) (by decide) hf nz fail

end Q5Bounds.Frontend.SetProof.Row.Rejection.Probe
end
