import Q5Bounds.Q5.Lower.Frontend.CodeRowDecoderBase
import Q5Bounds.Q5.Lower.Frontend.CodeRowReportShared

/-! # Excluding a failed local test at the current proof line

The scanner reads ten entries at height zero. Supply them from the
opened book and line, without assuming either a tag inequality or a
particular bound for the search. The local failure remains
available when the scanner extends the row to choose that bound.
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

private def observed : List (HF.Formula 17) :=
  [number 12, number 16, pairAt Line.requestRoot 12 16, .eq 7 16,
    number 11, pairAt reach 7 11, number 6, number 5, number 4, Recognize.shape 11 6 5 4]

private theorem scanLine : LineData observed 12 16 7 11 6 5 4 := by
  have row (j : Fin 10) : AddSeed.Pf observed (observed.get j) 0 :=
    AddSeed.get (List.get_mem observed j)
  exact ⟨row 0,row 1,row 2,row 3,row 4,row 5,row 6,row 7,row 8,row 9⟩

private theorem observations : ∀ p ∈ observed, Pf seeded p 288 := by
  let Ξ := rowOf lookupLaws
  have g := atRow Ξ
  have i := Recognize.into (Row.opened Ξ) 7 Recognize.fields
  have h := carry i (Row.header Ξ).2
  have nt := carry i (Row.numeric Ξ).1
  have rr := carry i (Row.details Ξ).path
  rw [Line.rename_number] at nt
  rw [Children.renamePairAt] at rr
  have w := Recognize.numbers Ξ
  have supply {p : HF.Formula 17} {d : Nat} (a : Pf (tableOf lookupLaws) p d)
      (le : d ≤ 288) : Pf seeded p 288 := extra _ (pad a le)
  simp only [observed,List.forall_mem_cons,List.not_mem_nil,IsEmpty.forall_iff,
    implies_true,and_true]
  exact ⟨supply (input g) (by decide),supply (root g).1 (by decide),
    supply (root g).2 (by decide),supply h (by decide),supply nt (by decide),
    supply rr (by decide),supply w.header (by decide),supply w.tag (by decide),
    supply w.payload (by decide),supply w.node (by decide)⟩

theorem contradictLocal (scan : Shared) {p : MatrixEval.P} {d : Nat}
    (loc : Trail.Local p) (path : Expand p unannotated d) (dh : d ≤ 2^230) {n : Nat} {Γ : List (HF.Formula n)}
    {f : Fin 17 → Fin n} (hf : Force.extend f seeded Γ)
    (bad : ∀ {m : Nat} {Δ : List (HF.Formula m)} {g : Fin n → Fin m},
      Force.extend g Γ Δ → ∀ L Z l D M,
      Bounded Δ L (g (f 12)) (g (f 11)) (g (f 6)) (g (f 5)) (g (f 4)) →
      LineData Δ (g (f 12)) (g (f 16)) (g (f 7)) (g (f 11)) (g (f 6)) (g (f 5)) (g (f 4)) →
      Pf Δ (Probe.bad p L Z (g (f 12)) l D M (g (f 11)) (g (f 6)) (g (f 5)) (g (f 4)))
        (2^239)) :
    Pf Γ .bot (2^242) := by
  let row := observed.map (rename f) ++ Γ
  have old : Force.extend id Γ row :=
    fun p hp => List.mem_append_right _ (Force.sameContext Γ p hp)
  have data : Force.extend f observed row :=
    fun _ hp => List.mem_append_left _ (List.mem_map_of_mem hp)
  have fail : BoundedFailure p row (f 12) (f 11) (f 6) (f 5) (f 4) := by
    intro m Δ g e L Z l D M b
    exact bad (Force.comp old e) L Z l D M b ((scanLine.map data).map e)
  have hit := scan loc ((lookupBase.map hf).map old) (scanLine.map data) fail
  have ready : ∀ p ∈ row, Pf Γ p 288 := by
    intro p hp
    rcases List.mem_append.mp hp with u | u
    · obtain ⟨q,v,rfl⟩ := List.mem_map.mp u
      exact carry hf (observations _ v)
    exact get u
  have promote := (path.inReport.chain Rejection.outer).search.reindex (fun _ => f 12)
  have report := promote.use (hit.supplyAll le_rfl ready)
    (by rw [depth_rename]; exact Rejection.searchSmall)
  have deny : Pf seeded ((Recognize.rejectAt 12).imp .bot) 24 :=
    extra _ (Recognize.noReject (rowOf lookupLaws))
  have h := carry hf deny
  rw [Recognize.rejectAt,rename,rename,Line.rename_comp] at h
  exact pad (ap h report) (by omega)

private theorem unaryLocal : Trail.Local badUnary := by unfold Trail.Local; decide +kernel

theorem contradictUnary (scan : Shared) {n : Nat} {Γ : List (HF.Formula n)}
    {f : Fin 17 → Fin n} (hf : Force.extend f seeded Γ)
    (bad : ∀ {m : Nat} {Δ : List (HF.Formula m)} {g : Fin n → Fin m},
      Force.extend g Γ Δ → ∀ L Z l D M,
      Bounded Δ L (g (f 12)) (g (f 11)) (g (f 6)) (g (f 5)) (g (f 4)) →
      LineData Δ (g (f 12)) (g (f 16)) (g (f 7)) (g (f 11)) (g (f 6)) (g (f 5)) (g (f 4)) →
      Pf Δ (Probe.bad badUnary L Z (g (f 12)) l D M (g (f 11)) (g (f 6)) (g (f 5)) (g (f 4)))
        (2^239)) :
    Pf Γ .bot (2^242) := by
  have w : Expand badUnary badRule 4 :=
    (Expand.right badMP badUnary).chain (Expand.right badTag _)
  have t : Expand badUnary badLine 17 := w.chain (Expand.left badRule badLogic)
  have c : Expand badUnary unannotated 30 := t.chain (Expand.left badLine badVacuity)
  exact contradictLocal scan unaryLocal c (by decide) hf bad

end Q5Bounds.Frontend.SetProof.Row.Rejection.Probe
end
