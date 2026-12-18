import Q5Bounds.Q5.Lower.Frontend.CodeHistoryAgreementGraph

/-! # The actual term and formula graph tests and their output guards -/
noncomputable section
namespace Q5Bounds.Frontend.SetProof.HistoryAgreement.Graph
open Q5Bounds.Q5.Lower
open LaverWA0 VonNeumannArithmetic
open CodeInduction
open SetArithmetic (rename)
open GraphKit (depth depth_and depth_rename)
open Strong
open private Line.rename_and Line.rename_comp Line.rename_number
  from Q5Bounds.Q5.Lower.Frontend.CodeLineTheory
variable {n m d e : Nat} {Γ : List (HF.Formula n)} {p q t : HF.Formula n}
    {Δ : List (HF.Formula m)} {ρ : Fin n → Fin m} {θ : Fin 1 → Fin n}
    {g f a b c x y i j U : Fin n}

open private Line.rename_ex from Q5Bounds.Q5.Lower.Frontend.CodeLineTheory
open DecoderLookup (orderedDepth numberDepth entryDepth)
open GraphKit (depth_ex)
variable {w : Fin n} {σ : Fin 4 → Fin n} {P : HF.Formula 6}

/-- The interleaved pair slot is skipped by both reading templates. -/
def termRead : HF.Formula 6 := DecoderLookup.readF 4 2 3 1 0

def formulaRead : HF.Formula 6 :=
  rename (Source.Forcing.Decoder.four 2 3 1 0) Line.satF

theorem paidTerm : select termRead ∈ DecoderLookup.tests := by
  have h : select termRead = DecoderLookup.termGraph := by
    simp only [select,result,termRead,DecoderLookup.termGraph,DecoderLookup.readF,
      DecoderLookup.histF,DecoderLookup.matchesF,DecoderLookup.iffF,
      Line.rename_ex,Line.rename_and,rename,Order.renameEntry,renameTerm]
    rfl
  rw [h]
  exact List.mem_append_right _ (.tail _ (.tail _ List.mem_cons_self))

theorem paidFormula : select formulaRead ∈ DecoderLookup.tests := by
  have h : select formulaRead = DecoderLookup.formulaGraph := by
    rw [select,result,formulaRead,Line.rename_comp,Source.Forcing.Decoder.four_map]
    rfl
  rw [h]
  exact List.mem_append_right _ (.tail _ (.tail _ (.tail _ List.mem_cons_self)))

theorem construct (s : Site Γ U) (k : select P ∈ DecoderLookup.tests) (σ : Fin 4 → Fin n) :
    Pf Γ (subset (select P) U σ) 10 := by
  obtain ⟨_,i⟩ := s.testInputs
  exact separate (paid i k) ((DecoderLookup.small k).trans (by decide)) U σ

theorem termAt (σ : Fin 4 → Fin n) (i x : Fin n) :
    result termRead σ i x = DecoderLookup.readF (σ 2) (σ 0) (σ 1) i x := by
  simp only [result,termRead,DecoderLookup.readF,DecoderLookup.histF,DecoderLookup.matchesF,
    DecoderLookup.iffF,Line.rename_ex,Line.rename_and,rename,Order.renameEntry,renameTerm]
  rfl

theorem formulaAt (σ : Fin 4 → Fin n) (i x : Fin n) :
    result formulaRead σ i x = rename (Source.Forcing.Decoder.four (σ 0) (σ 1) i x) Line.satF := by
  rw [result,formulaRead,Line.rename_comp,Source.Forcing.Decoder.four_map]
  rfl

theorem termSize : depth termRead ≤ 500 :=
  (DecoderLookup.readDepth ..).le.trans (by decide)

theorem formulaSize : depth formulaRead ≤ 500 := by
  rw [formulaRead,depth_rename]
  decide +kernel

def Guard (P : HF.Formula 6) : Prop :=
  ∀ {n : Nat} {Γ : List (HF.Formula n)} {σ : Fin 4 → Fin n} {i x : Fin n},
    Pf Γ (result P σ i x) 0 → Pf Γ (.mem x (σ 0)) 128

private theorem project {p q : HF.Formula (n+1)}
    (a : Pf Γ (ex (andF p (andF (.mem x.succ U.succ) q))) 0)
    (b : depth (ex (andF p (andF (.mem x.succ U.succ) q))) ≤ 500) :
    Pf Γ (.mem x U) 128 := by
  let A := andF p (andF (.mem x.succ U.succ) q)
  let Θ := A :: Γ.map (rename Fin.succ)
  have h : Pf Θ A 0 := get List.mem_cons_self
  have u := room (p:=ex A) (by unfold A; omega)
  rw [depth_ex] at b
  have v := h.right (fit (by omega))
  rw [depth_and] at b
  have w := v.left (fit (by omega))
  exact pad (a.exE (q:=.mem x U) w u (of_decide_eq_true rfl)) (by decide)

theorem termGuard : Guard termRead := by
  intro n Γ σ i x h
  rw [termAt] at h
  exact project h ((DecoderLookup.readDepth (σ 2) (σ 0) (σ 1) i x).le.trans (by decide))

open private Q5Bounds.Frontend.Source.Forcing.Decoder.test
  from Q5Bounds.Q5.Lower.Frontend.SatisfactionLogic

theorem formulaGuard : Guard formulaRead := by
  intro n Γ σ i x h
  have b : depth (result formulaRead σ i x) ≤ 500 := by
    rw [result,depth_rename]
    exact formulaSize
  rw [formulaAt] at h b
  unfold Line.satF Source.Forcing.SyntaxStep.satF at h b
  rw [Line.rename_ex,Line.rename_and] at h b
  unfold Source.Forcing.Decoder.recursion at h b
  dsimp only at h b
  rw [renameFormula] at h b
  exact project h b

end Q5Bounds.Frontend.SetProof.HistoryAgreement.Graph
end
