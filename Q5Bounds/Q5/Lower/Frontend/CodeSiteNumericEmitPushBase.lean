import Q5Bounds.Q5.Lower.Frontend.CodeSiteNumericTrackSuccBase
import Q5Bounds.Q5.Lower.Frontend.CodeSiteNumericTrackZeroLive
import Q5Bounds.Q5.Lower.Frontend.CodeDecoderNextRows

/-! # Increasing a tracked stack index while preserving the recorded value -/
noncomputable section
namespace Q5Bounds.Frontend.SetProof.Prepared.Comparison.Root.Proof.Scan.Truth
open Q5Bounds.Q5.Lower
open LaverWA0 VonNeumannArithmetic CodeInduction
open SetArithmetic (rename three)
open Strong (Pf K pad carry ap get extra)
open Source.Forcing.Arithmetic.Test (pairF numeralF)
open GraphKit (depth depth_rename)
open Search.Reflection.Operation.Forward.Joint (adjoinF)
open Row.Rejection.Trail (Fits done)
open private Line.rename_plus Line.rename_number Line.rename_num Line.rename_pair Line.rename_ex Line.rename_and
  from Q5Bounds.Q5.Lower.Frontend.CodeLineTheory
variable {n m d e k : Nat} {Γ : List (HF.Formula n)} {Δ : List (HF.Formula m)}
  {g : Fin n → Fin m} {a u v w t i j x y z o r W N H D A R U T p b c σ τ τ' h j' r' z' u' : Fin n}
  {G : HF.Formula 1} {s : Fin 6 → Fin n} {Λ : List (HF.Formula 0)}
open Least (someIn)
open Row.MP (sat satMap satDepth)
open Row.MP.Witness.Reach (Base)
open Row.MP.Tag (mapPair mapLit)
open GraphKit (depth_and depth_ex)
open GuardRewrite (Bi)
open private Line.rename_comp from Q5Bounds.Q5.Lower.Frontend.CodeLineTheory
variable {Q : HF.Formula n}

open Q5Bounds.Choice.SetForcing.Certificate (tripleF)
open private Row.MP.parts from Q5Bounds.Q5.Lower.Frontend.CodeRowMPInversion
open private Least.liveNum from Q5Bounds.Q5.Lower.Frontend.CodeSiteNumericLeastGuardDrop
open private withTrackAt from Q5Bounds.Q5.Lower.Frontend.CodeSiteNumericVariableTracked

private theorem pushValue (B : Tag.Supplied Γ G s Λ) (add : adjoinF ∈ Λ)
    (live : Pf Γ (.mem τ (s 2)) 0) (ord : Pf Γ (ordered a τ τ') 0)
    (live' : Pf Γ (.mem τ' (s 2)) 0) (ny : Pf Γ (number y) 0)
    (ny' : Pf Γ (number t) 0) (step : Pf Γ (successor y t) 0)
    (val : Pf Γ (variableValue (s 2) (s 4) τ y v) 0) :
    Pf Γ (andF (.mem v (s 2)) (variableValue (s 2) (s 4) τ' t v)) (2^233) := by
  refine pad (Row.Unary.Alignment.withTagZero (d:=2^232+2^230+5000)
    B.basis (pad ny' (by decide)) (by rw [depth_and,depth,valueSize]; decide) ?_) (by decide)
  intro m Δ g e c nc tag
  let C := B.map e
  have v₀ := carry e val
  have o := carry e ord
  rw [valueMap] at v₀
  rw [Order.renameOrdered] at o
  have live₂ : Pf Δ (.mem (g τ') (g (s 2))) 0 := carry e live'
  have h := olderValue C add (carry e live) o live₂ (Row.MP.numMap e ny) (c:=g t)
    (carry e step) tag v₀
  let P := tripleF (g (s 4)) c (g τ') (g v)
  let l := Force.addContext Δ P
  have z : Pf (P::Δ) P 0 := get List.mem_cons_self
  have ly := liveTriple (y:=g v) (C.map l) (extra P live₂) (extra P nc) z
  have out := valueIntro (pad (Least.liveNum (C.map l).ground (extra P nc)) (by decide))
    (pad (extra P nc) (by decide)) (pad (extra P tag) (by decide)) (pad z (by decide))
  rw [Line.rename_and,rename,valueMap]
  have q := ly.andI out (Strong.fit (by rw [depth_and,depth,valueSize];decide))
  exact pad (q.inlineProof h) (by decide)

private theorem nextSum (A : Base Γ) (l : Pf Γ (plus x r y) 150)
    (step : Pf Γ (successor r r') 0) (t₁ : Pf Γ (successor y t) 0) :
    Pf Γ (plus x r' t) 1600 := by
  let P := plus x r y
  have a := (A.map (Force.addContext Γ P)).facts.data
  have b := DecoderArithmetic.Unpair.advanceSum (x:=x) (i:=r) (z:=y) (j:=r') (v:=t) a
    (AddSeed.get List.mem_cons_self) (extra P step).arithmetic (extra P t₁).arithmetic
  exact pad ((b.enlarge (show AddSeed.K ≤ K by decide) le_rfl).inlineProof l) (by decide)

def trackEntry (U T σ τ i w r : Fin n) :=
  let g := shiftSlots n 3
  someIn U <| someIn U.succ <| someIn U.succ.succ <|
    trackAt (g U) (g T) (g σ) (g τ) (g i) (g w) (g r) 2 1 0

theorem trackEntryMap (g : Fin n → Fin m) :
    rename g (trackEntry U T σ τ i w r) =
    trackEntry (g U) (g T) (g σ) (g τ) (g i) (g w) (g r) := by
  simp only [trackEntry,someIn,Line.rename_ex,Line.rename_and,trackAtMap,rename]
  rfl

theorem trackEntrySize (U T σ τ i w r : Fin n) :
    depth (trackEntry U T σ τ i w r) ≤ 500 := by
  unfold trackEntry
  simp only [someDepth]
  have h := trackAtSize ((shiftSlots n 3) U) ((shiftSlots n 3) T) ((shiftSlots n 3) σ)
    ((shiftSlots n 3) τ) ((shiftSlots n 3) i) ((shiftSlots n 3) w) ((shiftSlots n 3) r) 2 1 0
  omega

private theorem setEntry (lx : Pf Γ (.mem x U) 1000) (lt : Pf Γ (.mem t U) 1000)
    (nx : Pf Γ (number x) 1000) (nt : Pf Γ (number t) 0)
    (l : Pf Γ (plus i w x) 1000) (r' : Pf Γ (plus x r t) 1600)
    (vs : Pf Γ (variableValue U T σ i v) 1000)
    (vt : Pf Γ (andF (.mem v U) (variableValue U T τ t v)) (2^233)) :
    Pf Γ (trackEntry U T σ τ i w r) (2^233+600) := by
  obtain ⟨lv,v',_⟩ := Row.MP.parts vt (by rw [depth_and,depth,valueSize];decide)
  have out : Fits Γ (trackEntry U T σ τ i w r) (2^233+600) := by
    unfold trackEntry someIn
    apply Fits.pad (d:=_)
    · apply Fits.some x
      simp only [Line.rename_and,Line.rename_ex,trackAtMap,rename]
      apply Fits.and (done lx)
      apply Fits.some t
      simp only [Line.rename_and,Line.rename_ex,trackAtMap,rename]
      apply Fits.and (done lt)
      apply Fits.some v
      simp only [Line.rename_and,trackAtMap,rename]
      exact (done lv).and ((done nx).and ((done nt).and ((done l).and
        ((done r').and ((done vs).and (done v'))))))
    · decide
  exact out ((trackEntrySize ..).trans (by decide))

end Q5Bounds.Frontend.SetProof.Prepared.Comparison.Root.Proof.Scan.Truth
end
