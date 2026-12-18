import Q5Bounds.Q5.Lower.Frontend.CodeSiteNumericVariableUnique
import Q5Bounds.Q5.Lower.Frontend.CodeSiteTagAtomValue

/-! # From variable evaluation to an equality in the supplied diagram -/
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
open private Row.MP.parts from Q5Bounds.Q5.Lower.Frontend.CodeRowMPInversion
open private alignTriple from Q5Bounds.Q5.Lower.Frontend.CodeSiteNumericVariableUnique
open private Least.tagNum Least.liveNum from Q5Bounds.Q5.Lower.Frontend.CodeSiteNumericLeastGuardDrop
variable {R : HF.Formula 1} {π : Fin 6 → Fin n} {Λ : List (HF.Formula 0)}
  {c t s l a' b' : Fin n}

theorem valueTriple (A : Base Γ) (tb : Pf Γ (tagged 0 b z) 0)
    (val : Pf Γ (variableValue U T τ z u) 0) :
    Pf Γ (tripleF T b τ u) 530000 := by
  refine pad (withValue (Q:=tripleF T b τ u) (d:=520000) val
    (of_decide_eq_true rfl) ?_) (by decide)
  intro m Δ f e v _ h eq
  have C := A.map e
  have same := Row.Unary.Lookup.boundCodeSame C h
    (pad (Row.MP.Tag.mapTag e tb) (by decide)) (Order.AtRank.refl (by decide) C.eq (f z))
  rw [tripleMap]
  exact alignTriple C (pad same (by decide)) eq

private theorem transportOutput (E : Order.EqEnv Γ) (h : Pf Γ (.eq a u) (2^234+32))
    (src : Pf Γ (tripleF T b τ a) 24) : Pf Γ (tripleF T b τ u) (2^234+500) := by
  have l (v : Fin n) := pad (Order.AtRank.refl (k:=K) (by decide) E v)
    (show 2 ≤ 2^234+40 by decide)
  have agree : Order.AtRank.Agree K Γ (four T b τ a) (four T b τ u) (2^234+40) := by
    refine Fin.cases ?_ (Fin.cases ?_ (Fin.cases ?_ (Fin.cases ?_ fun i => i.elim0)))
    · exact ⟨l T,l T⟩
    · exact ⟨l b,l b⟩
    · exact ⟨l τ,l τ⟩
    · exact ⟨pad h (by decide),pad (Order.AtRank.symm (by decide) E h) (by decide)⟩
  have cut := Order.AtRank.congr E (tripleF 0 1 2 3)
    (by rw [GuardRewrite.Lookup.tripleDepth];decide) _ _ agree (by decide)
  rw [tripleMap,tripleMap,GuardRewrite.Lookup.tripleDepth] at cut
  exact pad (ap cut src) (by decide)

private theorem inspectEquality
    (B : Tag.Supplied Γ R π Λ) (live : Pf Γ (.mem τ (π 2)) 0)
    (nc : Pf Γ (number c) 512) (tc : Pf Γ (tagged 0 c l) 0)
    (given : Pf Γ (tripleF (π 4) c τ u) 530000) :
    Move Γ (tuple 3 (π 4) τ b c a v) (tripleF (π 4) b τ u) (2^234+502) := by
  intro lo hi
  let P := tuple 3 (π 4) τ b c a v
  obtain ⟨left,z,_,sm⟩ := Row.MP.parts (get (d:=0) (p:=P) (Γ:=P::Γ) List.mem_cons_self) lo
  obtain ⟨right,eq,_⟩ := Row.MP.parts z sm
  have N := B.map (Force.addContext Γ P)
  have known := Tag.singleValue N (extra P live) (extra P nc)
    (pad (extra P tc) (by decide)) (pad (extra P given) (by decide)) right
  have aEq : Pf (P::Γ) (.eq a v) 48 := eq
  have same := Order.AtRank.trans (by decide) N.basis.eq aEq known
  exact close lo hi (transportOutput N.basis.eq (pad same (by decide)) left)

theorem readEquality
    (B : Tag.Supplied Γ R π Λ) (live : Pf Γ (.mem τ (π 2)) 0)
    (nc : Pf Γ (number c) 512) (tc : Pf Γ (tagged 0 c l) 0)
    (given : Pf Γ (tripleF (π 4) c τ u) 530000) :
    Move Γ (meaning 3 (π 4) τ b c) (tripleF (π 4) b τ u) (2^234+502+54+54) := by
  refine Move.eliminate (Move.eliminate ?_)
  have fresh {m} (D : List (HF.Formula m)) :
      Force.extend Fin.succ D (D.map (rename Fin.succ)) := fun _ h => List.mem_map_of_mem h
  have e := Force.comp (fresh Γ) (fresh _)
  have r := carry e given
  rw [tripleMap] at r
  rw [tripleMap,tripleMap]
  have hn := Row.MP.numMap e nc
  have ht := Row.MP.Tag.mapTag e tc
  exact inspectEquality (a:=1) (v:=0) (B.map e) (carry e live) hn ht r

end Truth
end Q5Bounds.Frontend.SetProof.Prepared.Comparison.Root.Proof.Scan
end
