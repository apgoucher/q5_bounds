import Q5Bounds.Q5.Lower.Frontend.CodeSiteNumericTrackValue

/-! # An emitted equality has the value of the tracked source variable

The diagram can choose its two witnesses freely. Functionality of
evaluation at a variable identifies its second witness with u, hence
the first one also has value u. Conversely use u for both witnesses.
-/
noncomputable section
namespace Q5Bounds.Frontend.SetProof.Prepared.Comparison.Root.Proof.Scan
open Q5Bounds.Q5.Lower
open Q5Bounds.Choice.SetForcing.Certificate (tripleF)
open LaverWA0 VonNeumannArithmetic CodeInduction
open Source.Forcing.Arithmetic.Test (pairF numeralF tagged)
open Source.Forcing.Decoder (four)
open SetArithmetic (rename)
open GraphKit (depth depth_ex depth_and)
open HistoryAgreement.Graph (Ground)
open Row.Rejection.Term (tripleMap)
open Row.Rejection.Probe.Logic.Special.Alignment (index indexMap indexSize)
open Row.MP (sat satMap)
open private Line.rename_number Line.rename_num Line.rename_pair Line.rename_plus
  Line.rename_and Line.rename_ex from Q5Bounds.Q5.Lower.Frontend.CodeLineTheory
variable {n m d k j : Nat} {Γ : List (HF.Formula n)} {ρ : Fin k → Fin n}
   {U T D H σ τ x y i z a N h p b w r u v : Fin n} {good : HF.Formula 1}

namespace Truth
open Least (someIn)
open Strong (Pf K pad carry extra get ap fit)
open Row.MP.Witness.Reach (Base)
open Row.MP (Move satDepth)
open Row.Rejection.Probe.Logic.Special.Alignment (Atomic meaning meaningSize rel relMap tuple)
open Row.Recognize (close)
open private Least.tagNum Least.liveNum from Q5Bounds.Q5.Lower.Frontend.CodeSiteNumericLeastGuardDrop
variable {R : HF.Formula 1} {π : Fin 6 → Fin n} {Λ : List (HF.Formula 0)}
  {c t s l a' b' : Fin n}

open DecoderArithmetic (Build done)
open Row.Propositional (law)

private theorem writeEquality (A : Base Γ)
    (left : Pf Γ (tripleF T b τ u) 530000) (right : Pf Γ (tripleF T c τ u) 530000) :
    Pf Γ (meaning 3 T τ b c) (530000+72) := by
  have h : Build Γ (meaning 3 T τ b c) K (530000+72) := by
    apply Build.two u u
    rw [Line.rename_and,tripleMap,Line.rename_and,tripleMap,relMap]
    have eu := pad (Order.AtRank.refl (k:=K) (by decide) A.eq u) (show 2 ≤ 530000 by decide)
    exact (done left).and ((done right).and (done eu))
  exact h (fit ((meaningSize ..).trans (by decide)))

private theorem fromTriple (G : Ground Γ U) (tb : Pf Γ (tagged 0 b z) 0)
    (v : Pf Γ (tripleF T b τ u) (2^234+620)) :
    Pf Γ (variableValue U T τ z u) (2^234+3900) := by
  let W := tripleF T b τ u
  have nb := Least.tagNum tb
  have lb := Least.liveNum G nb
  have r : Pf (W::Γ) (variableValue U T τ z u) 3200 :=
    valueIntro (pad (extra W lb) (by decide)) (pad (extra W nb) (by decide))
      (pad (extra W tb) (by decide)) (get List.mem_cons_self)
  exact pad (r.inlineProof v) (by decide)

private theorem variableStep (B : Tag.Supplied Γ R π Λ)
    (live : Pf Γ (.mem τ (π 2)) 0)
    (H : Atomic Γ 3 p b c)
    (tb : Pf Γ (tagged 0 b z) 0) (tc : Pf Γ (tagged 0 c l) 0)
    (val : Pf Γ (variableValue (π 2) (π 4) τ l u) 0) :
    Pf Γ (agreement (π 2) (π 4) (π 3) p τ z u) (2^234+5000) := by
  let P := sat (π 2) (π 3) p τ
  let Q := variableValue (π 2) (π 4) τ z u
  let M := meaning 3 (π 4) τ b c
  have sp : depth P ≤ 2000 := (satDepth ..).le.trans (by decide)
  have sq : depth Q ≤ 2000 := (valueSize ..).le.trans (by decide)
  have sm : depth M ≤ 2000 := (meaningSize ..).trans (by decide)
  have ev := Tag.atomicReading B.basis B.ground B (pad live (by decide)) (.inr rfl) H
  have fitPM := fit (p:=law P M) (by
    simp only [P,M,law,depth_and,depth,satDepth]
    have := meaningSize 3 (π 4) τ b c
    omega)
  have right := valueTriple B.basis tc val
  have trans := readEquality (b:=b) B live H.right tc right sm (of_decide_eq_true rfl)
  have premise := ap (extra P (ev.left fitPM)) (get (d:=0) List.mem_cons_self)
  have out := ap (extra P trans) premise
  have forward : Pf (P::Γ) Q (2^234+3900) :=
    fromTriple (B.ground.map (Force.addContext Γ P)) (extra P tb) (pad out (by decide))
  have A := B.basis.map (Force.addContext Γ Q)
  have left := valueTriple (U:=π 2) (T:=π 4) (τ:=τ) (u:=u) A (extra Q tb)
    (get List.mem_cons_self)
  have reverse := ap (extra Q (ev.right fitPM)) (writeEquality A left (extra Q right))
  exact pad ((close sp sq forward).andI (close sq sp reverse)
    (fit (by simp only [P,Q,depth_and,depth,satDepth,valueSize];decide))) (by decide)

theorem variableEq (B : Tag.Supplied Γ R π Λ) (live : Pf Γ (.mem τ (π 2)) 0)
    (np : Pf Γ (number p) 0)
    (tb : Pf Γ (tagged 0 b z) 0) (tc : Pf Γ (tagged 0 c l) 0)
    (t3 : Pf Γ (numeralF t 3) 0) (outer : Pf Γ (pairF t s p) 0)
    (inner : Pf Γ (pairF b c s) 0)
    (val : Pf Γ (variableValue (π 2) (π 4) τ l u) 0) :
    Pf Γ (agreement (π 2) (π 4) (π 3) p τ z u) (2^235) := by
  let L := number b
  let M := number c
  let Δ := M :: L :: Γ
  have e := Force.comp (Force.addContext Γ L) (Force.addContext _ M)
  have lift {P : HF.Formula n} (h : Pf Γ P 0) : Pf Δ P 0 := extra M (extra L h)
  have H : Atomic Δ 3 p b c :=
    ⟨pad (lift np) (by decide),get (.tail _ List.mem_cons_self),get List.mem_cons_self,
      t,s,c,lift t3,lift outer,lift inner,rfl⟩
  have h := variableStep (B.map e) (lift live) H (lift tb) (lift tc) (lift val)
  exact pad ((h.inlineProof (extra L (Least.tagNum tc))).inlineProof
    (Least.tagNum tb)) (by decide)

end Truth
end Q5Bounds.Frontend.SetProof.Prepared.Comparison.Root.Proof.Scan
end
