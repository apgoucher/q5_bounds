import Q5Bounds.Q5.Lower.Frontend.CodeRowShiftStep
import Q5Bounds.Q5.Lower.Frontend.CodeRowShiftValue

/-! # Producing a complete reassignment by numerical induction -/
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

open Rejection.Trail (Fits done)
open Rejection.Trail.Native (casesAt)
open Strong (carry extra bind)
open Search.Reflection.Operation.Forward.Joint (adjoinF insertAt)
open HistoryAgreement.Graph (Ground)
open MP.Witness.Reach (Base)
variable {s t g p v b y j c : Fin n} {P : HF.Formula n}

private theorem markRetained (old : Pf Γ (marked g) 0) (ins : Pf Γ (insertAt g p s) 0) :
    Pf Γ (marked s) 512 := by
  refine pad (takeBoth (Q:=marked s) (d:=300) old ((markedDepth ..).trans (by decide))
    ((markedDepth ..).trans (by decide)) ?_) (by decide)
  intro Δ e empty' inside
  have k : Pf Δ (insertAt g.succ p.succ s.succ) 0 := carry e ins
  have l : Pf Δ (orF (.mem 0 g.succ) (.eq 0 p.succ)) 13 :=
    Fits.left _ (done inside) (of_decide_eq_true rfl)
  have t := ap ((Lookup.member k 0).right (of_decide_eq_true rfl)) l
  rw [markedMap]
  refine pad (Fits.some (a:=andF (empty 0) (.mem 0 s.succ.succ)) (d:=51) 0 ?_
    ((markedDepth s.succ).trans (by decide))) (by decide)
  exact (done empty').and (done t)

private theorem withEntry (G : Ground Γ U) (add : Order.closed n adjoinF ∈ Γ)
    (na : Pf Γ (number a) 0) (small : Pf Γ (.mem v U) 0) (g : Fin n)
    (sm : depth P ≤ 1000)
    (go : ∀ {m} {Δ : List (HF.Formula m)} {f : Fin n → Fin m},
       Force.extend f Γ Δ → ∀ p s, Pf Δ (.mem p (f U)) 0 →
       Pf Δ (ordered (f a) (f v) p) 0 → Pf Δ (insertAt (f g) p s) 0 →
       Pf Δ (rename f P) d) : Pf Γ P (d+1000) := by
  have k := HistoryAgreement.Graph.close G.closed (pad na (by decide)) (pad small (by decide))
  refine pad (takeBoth (d:=max 4 d + 48) (Q:=P) k
    (by simp only [depth_ex,depth_and,depth,orderedDepth]; decide) (by omega) ?_) (by omega)
  intro Δ e l o
  refine Lookup.openAdjoin (d:=d) (DecoderArithmetic.Values.closedMap e add)
    g.succ 0 (by rw [depth_rename]; omega) ?_
  intro m Θ f r s ins
  have ord := carry r o
  rw [Order.renameOrdered] at ord
  rw [Line.rename_comp]
  exact go (Force.comp e r) (f 0) s (carry r l) ord ins

private theorem appendEntry (A : Base Γ) (G : Ground Γ U)
    (add : Order.closed n adjoinF ∈ Γ)
    (terms : Pf Γ (rename (two U T) Line.termsF) 8192)
    (live : Pf Γ (.mem τ U) 8192) (next : Pf Γ (successor N j) 24)
    (lg : Pf Γ (.mem g U) 0) (mark : Pf Γ (marked g) 0)
    (old : Pf Γ (shiftGraph T τ h N g) 0)
    (na : Pf Γ (number a) 0) (tag : Pf Γ (tagged 1 a N) 0)
    (lv : Pf Γ (.mem v U) 0) (val : Pf Γ (shiftValue T τ h N v) 0) :
    Pf Γ (assignAt U T τ h j) (2^234+60000) := by
  refine pad (withEntry (d:=2^234+50000) G add na lv g
    ((assignSize U T τ h j).trans (by decide)) ?_) (by decide)
  intro m Δ f e p s lp ord ins
  have l := Lookup.adjoinLive (G.map e) (pad (carry e lg) (by decide)) (pad lp (by decide)) ins
  have r : Pf Δ (marked (f g)) 0 := carry e mark
  have t := carry e terms
  rw [Line.rename_comp,SetArithmetic.two_map] at t
  have o := carry e old
  rw [shiftGraphMap] at o
  have q := carry e val
  rw [shiftValueMap] at q
  have u := advanceGraph (A.map e) (G.map e) t (carry e live) o (j:=f j) (carry e next)
    (MP.Tag.mapTag e tag) q ord ins
  rw [assignMap]
  exact pad (assignIntro l (markRetained r ins) u) (by decide)

private theorem extendAssignment (A : Base Γ) (G : Ground Γ U)
    (paid : Order.closed n Rejection.Term.law ∈ Γ)
    (add : Order.closed n adjoinF ∈ Γ)
    (terms : Pf Γ (rename (two U T) Line.termsF) 8192)
    (live : Pf Γ (.mem τ U) 8192) (head : Pf Γ (.mem h U) 8192)
    (next : Pf Γ (successor N j) 24) (nN : Pf Γ (number N) 512)
    (ih : Pf Γ (assignAt U T τ h N) 51) :
    Pf Γ (assignAt U T τ h j) (2^237) := by
  refine pad (splitAssignment (d:=2^234+60000+2^236) ih
    ((assignSize U T τ h j).trans (by decide)) ?_) (by decide)
  intro m Δ f e g lg mark old
  rw [assignMap]
  have t := carry e terms
  rw [Line.rename_comp,SetArithmetic.two_map] at t
  refine useShift (d:=2^234+60000) (A.map e) (G.map e) (DecoderArithmetic.Values.closedMap e paid)
    t (carry e live) (carry e head) (MP.numMap e nN) ((assignSize ..).trans (by decide)) ?_
  intro r Θ b l a v na tag lv val
  have w := Force.comp e l
  have s := carry w terms
  rw [Line.rename_comp,SetArithmetic.two_map] at s
  have k := carry l old
  rw [shiftGraphMap] at k
  rw [assignMap]
  exact appendEntry (A.map w) (G.map w) (DecoderArithmetic.Values.closedMap w add)
    s (carry w live) (j:=b (f j)) (carry w next) (carry l lg)
    (carry l mark) k na tag lv val

theorem buildAssignment (A : Base Γ) (G : Ground Γ U)
    (paid : Order.closed n Rejection.Term.law ∈ Γ)
    (sep : Order.closed n (RawSeparate.sepF assignTest) ∈ Γ)
    (add : Order.closed n adjoinF ∈ Γ)
    (terms : Pf Γ (rename (two U T) Line.termsF) 8192)
    (live : Pf Γ (.mem τ U) 8192) (head : Pf Γ (.mem h U) 8192)
    (ni : Pf Γ (number i) 512) : Pf Γ (assignAt U T τ h i) (2^238) := by
  refine pad (assignByInduction (d:=2^237) G sep ni ?_ ?_) (by decide)
  · intro m Δ f e z o nz
    exact pad (beginAssignment (G.map e) (DecoderArithmetic.Values.closedMap e add) o nz
      (f T) (f τ) (f h)) (by decide)
  intro m Δ f e z j next nz _ ih
  have s := carry e terms
  rw [Line.rename_comp,SetArithmetic.two_map] at s
  exact extendAssignment (A.map e) (G.map e)
    (DecoderArithmetic.Values.closedMap e paid) (DecoderArithmetic.Values.closedMap e add)
    s (carry e live) (carry e head) next nz ih

end Q5Bounds.Frontend.SetProof.Row.Unary.Alignment
end
