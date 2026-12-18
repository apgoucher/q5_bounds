import Q5Bounds.Q5.Lower.Frontend.CodeRowBinderAlignRelation
import Q5Bounds.Q5.Lower.Frontend.CodeRowShiftEarly

/-! # The graph of free variables after generalisation -/
noncomputable section
namespace Q5Bounds.Frontend.SetProof.Row.Unary.Alignment
open Q5Bounds.Q5.Lower
open Q5Bounds.Choice.SetForcing.Certificate (tripleF)
open LaverWA0 VonNeumannArithmetic
open CodeInduction
open SetArithmetic (rename two)
open GraphKit (depth depth_ex depth_and depth_rename)
open Strong (Pf pad ap fit room get)
open DecoderLookup (orderedDepth entryDepth iffF)
open Source.Forcing.Arithmetic.Test (tagged)
open Rejection.Term (tripleMap)
open private Line.rename_number Line.rename_and Line.rename_comp Line.rename_ex Line.rename_or
  Line.rename_pair Line.rename_num from Q5Bounds.Q5.Lower.Frontend.CodeLineTheory

variable {n m d : Nat} {Γ : List (HF.Formula n)} {i T N a z x U L h τ : Fin n}

theorem markedMap (f : Fin n → Fin m) : rename f (marked a) = marked (f a) := rfl

theorem shiftValueMap (f : Fin n → Fin m) :
    rename f (shiftValue T τ h i x) = shiftValue (f T) (f τ) (f h) (f i) (f x) := by
  simp only [shiftValue,tagged,Line.rename_and,Line.rename_ex,Line.rename_or,rename,
    Line.rename_num,Line.rename_pair,Line.rename_number,tripleMap]
  rfl

theorem shiftGraphMap (f : Fin n → Fin m) :
    rename f (shiftGraph T τ h N a) = shiftGraph (f T) (f τ) (f h) (f N) (f a) := by
  simp only [shiftGraph,iffF,tagged,Line.rename_and,Line.rename_ex,rename,Line.rename_number,
    Line.rename_num,Line.rename_pair,Order.renameEntry,shiftValueMap]
  rfl

theorem shiftValueDepth (T τ h i x : Fin n) : depth (shiftValue T τ h i x) ≤ 900 := by
  have t := MP.Tag.tagSize (k:=1) (by decide) (0 : Fin (n+2)) 1
  have si : depth (successor 0 i.succ) = 7 := rfl
  have ei : depth (empty i) = 2 := rfl
  simp only [shiftValue,DecoderLookup.orDepth,depth_and,depth_ex,depth,si,ei,DecoderLookup.numberDepth,
    GuardRewrite.Lookup.tripleDepth]
  omega

theorem shiftGraphDepth (T τ h N a : Fin n) : depth (shiftGraph T τ h N a) ≤ 950 := by
  have t := MP.Tag.tagSize (k:=1) (by decide) (0 : Fin (n+2)) 1
  have d := shiftValueDepth T.succ.succ.succ τ.succ.succ.succ h.succ.succ.succ 2 0
  simp only [shiftGraph,DecoderLookup.iffDepth,depth_and,depth,entryDepth,DecoderLookup.numberDepth]
  omega

open HistoryAgreement.Graph (Ground)

theorem fieldsMap (f : Fin n → Fin m) :
    rename f (assignFields U T τ h N a) = assignFields (f U) (f T) (f τ) (f h) (f N) (f a) := by
  simp only [assignFields,Line.rename_and,rename,markedMap,shiftGraphMap]

theorem assignMap (f : Fin n → Fin m) :
    rename f (assignAt U T τ h N) = assignAt (f U) (f T) (f τ) (f h) (f N) := by
  rw [assignAt,Line.rename_ex,fieldsMap]
  rfl

theorem evalAssign (σ : Fin 4 → Fin n) (i : Fin n) :
    Strong.test assignTest σ i = assignAt (σ 0) (σ 1) (σ 2) (σ 3) i := by
  rw [Strong.test,assignTest,assignMap]
  rfl

theorem assignByInduction (G : Ground Γ U)
    (paid : Order.closed n (RawSeparate.sepF assignTest) ∈ Γ)
    (ni : Pf Γ (number i) 512)
    (zero : ∀ {m : Nat} {Δ : List (HF.Formula m)} {f : Fin n → Fin m}, Force.extend f Γ Δ →
      ∀ {z : Fin m}, Pf Δ (empty z) 24 → Pf Δ (number z) 512 →
        Pf Δ (assignAt (f U) (f T) (f τ) (f h) z) d)
    (step : ∀ {m : Nat} {Δ : List (HF.Formula m)} {f : Fin n → Fin m}, Force.extend f Γ Δ →
      ∀ {z j : Fin m}, Pf Δ (successor z j) 24 → Pf Δ (number z) 512 → Pf Δ (number j) 512 →
      Pf Δ (assignAt (f U) (f T) (f τ) (f h) z) 51 →
        Pf Δ (assignAt (f U) (f T) (f τ) (f h) j) d) :
    Pf Γ (assignAt U T τ h i) (d+2000) := by
  let σ := Source.Forcing.Decoder.four U T τ h
  have a : Strong.Cases Γ assignTest σ d :=
    ⟨assignTestDepth.trans (by decide),by
      intro m Δ f e z o nz
      rw [evalAssign]
      exact zero e o nz,by
      intro m Δ f e z j s nz nj ih
      rw [evalAssign] at ih ⊢
      exact step e s nz nj ih⟩
  refine pad (Strong.withDomain (d:=d+648) G.site.region
    (p:=assignAt U T τ h i) ((assignSize _ _ _ _ _).trans (by decide)) ?_) (by omega)
  intro m Δ f ext X w
  have u := (a.map ext).induct w (DecoderArithmetic.Values.closedMap ext paid)
    (y:=f i) (Strong.carry ext ni)
  rw [evalAssign] at u
  rw [assignMap]
  exact u

end Q5Bounds.Frontend.SetProof.Row.Unary.Alignment
end
