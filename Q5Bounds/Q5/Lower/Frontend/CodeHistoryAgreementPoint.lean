import Q5Bounds.Q5.Lower.Frontend.CodeHistoryAgreementCut
import Q5Bounds.Q5.Lower.Frontend.CodeHistoryAgreementTemp
import Q5Bounds.Q5.Lower.Frontend.CodeRowMPHistory

/-! # Two concrete step equations in the temporary graph -/
noncomputable section
namespace Q5Bounds.Frontend.SetProof.HistoryAgreement.Graph
open Q5Bounds.Q5.Lower
open LaverWA0 VonNeumannArithmetic
open CodeInduction
open SetArithmetic (rename)
open GraphKit (depth depth_and depth_rename)
open Strong
open private Line.rename_and Line.rename_number
  from Q5Bounds.Q5.Lower.Frontend.CodeLineTheory
variable {n m d e : Nat} {Γ : List (HF.Formula n)} {p q t : HF.Formula n}
    {Δ : List (HF.Formula m)} {ρ : Fin n → Fin m} {θ : Fin 1 → Fin n}
    {g f a b c x y i j U : Fin n}

open DecoderLookup (iffF iffDepth numberDepth entryDepth)
open GraphKit (depth_ex)
variable {w : Fin n} {σ : Fin 4 → Fin n} {P : HF.Formula 6}

open DecoderLookup (histF stepF matchesF)
variable {L s D : Fin n}

theorem termMatchesMap (ρ : Fin n → Fin m) (L U s g i : Fin n) :
    rename ρ (matchesF L U s g i) = matchesF (ρ L) (ρ U) (ρ s) (ρ g) (ρ i) := by
  simp only [matchesF,iffF,Line.rename_and,rename,Order.renameEntry,renameTerm]
  rfl

theorem termHistoryMap (ρ : Fin n → Fin m) (L U s g i : Fin n) :
    rename ρ (histF L U s g i) = histF (ρ L) (ρ U) (ρ s) (ρ g) (ρ i) := by
  rw [histF,rename,rename,rename,termMatchesMap]
  rfl

theorem termAtHistory (s0 : Site Γ U) (ni : Pf Γ (number i) 512)
    (h : Pf Γ (histF L U s g i) 51)
    (rep : Pf Γ (iffF (entry g i x) (DecoderLookup.readF L U s i x)) 8400) :
    Pf Γ (iffF (entry g i x) (stepF L U s g i x)) 132000 := by
  let A := histF L.succ U.succ s.succ 0 i.succ
  let B := stepF L.succ U.succ s.succ 0 i.succ x.succ
  refine atHistory (A:=A) (B:=B) g ?_ ?_ rep
    ((DecoderLookup.readDepth ..).le.trans (by decide)) (of_decide_eq_true rfl) ?_
  · unfold A
    rw [termHistoryMap]
    exact h
  · unfold B
    rw [renameTerm]
    rfl
  · intro h0
    let e := Strong.bind Γ (andF A B)
    have v := carry e h
    have k := carry e ni
    rw [termHistoryMap] at v
    rw [Line.rename_number] at k
    rw [renameTerm]
    exact (s0.map e).termCut (g:=0) (f:=g.succ) x.succ k h0 v

open Row.MP (hist sat stepEq)

theorem syntaxStep (U D g i x : Fin n) :
    Row.MP.step U D g i x = syntaxRec.formula U D g i x :=
  stepEq U D g i x

theorem syntaxHist (U D g i : Fin n) :
    hist U D g i = syntaxRec.historyF U D g i := by
  rw [hist,Row.MP.point,stepEq]
  rfl

theorem formulaAtHistory (s0 : Site Γ U) (ni : Pf Γ (number i) 512)
    (h : Pf Γ (hist U D g i) 51)
    (rep : Pf Γ (iffF (entry g i x) (sat U D i x)) 8400) :
    Pf Γ (iffF (entry g i x) (Row.MP.step U D g i x)) 132000 := by
  let A := hist U.succ D.succ 0 i.succ
  let B := Row.MP.step U.succ D.succ 0 i.succ x.succ
  refine atHistory (A:=A) (B:=B) g ?_ ?_ rep
    ((Row.MP.satDepth ..).le.trans (by decide)) (of_decide_eq_true rfl) ?_
  · unfold A
    rw [Row.MP.histMap]
    exact h
  · unfold B
    rw [Row.MP.stepMap]
    rfl
  · intro h0
    let e := Strong.bind Γ (andF A B)
    have v := carry e h
    have k := carry e ni
    rw [Row.MP.histMap] at v
    rw [Line.rename_number] at k
    have r : Pf (andF A B :: Γ.map (rename Fin.succ)) (syntaxRec.historyF U.succ D.succ 0 i.succ) 51 := by
      rw [← syntaxHist]
      exact h0
    rw [syntaxHist] at v
    have y := (s0.map e).formulaCut (D:=D.succ) (g:=0) (f:=g.succ) x.succ k r v
    rw [← syntaxStep,← syntaxStep] at y
    rw [Row.MP.stepMap]
    exact y

theorem Ground.termPoint (a : Ground Γ (σ 0))
    (lawful : Pf Γ (law (select termRead) (σ 0) g σ) 0) (ni : Pf Γ (number i) 512)
    (h : Pf Γ (histF (σ 2) (σ 0) (σ 1) g i) 51) :
    Pf Γ (matchesF (σ 2) (σ 0) (σ 1) g i) 132004 := by
  have e : Force.extend Fin.succ Γ (Γ.map (rename Fin.succ)) :=
    fun _ v => List.mem_map_of_mem v
  have v := carry e h
  have k := carry e ni
  have z := carry e lawful
  rw [termHistoryMap] at v
  rw [Line.rename_number] at k
  rw [renameLaw] at z
  have w := termAtHistory (a.site.map e) k v ((a.map e).termEntry (σ:=Fin.succ ∘ σ) (g:=g.succ) z k 0)
  exact w.allI.enlarge (max_le le_rfl
    (fit (p:=matchesF (σ 2) (σ 0) (σ 1) g i)
      (by rw [DecoderLookup.matchesDepth]; decide))) le_rfl

theorem Ground.formulaPoint (a : Ground Γ (σ 0))
    (lawful : Pf Γ (law (select formulaRead) (σ 0) g σ) 0) (ni : Pf Γ (number i) 512)
    (h : Pf Γ (hist (σ 0) (σ 1) g i) 51) :
    Pf Γ (Row.MP.point (σ 0) (σ 1) g i) 132004 := by
  have e : Force.extend Fin.succ Γ (Γ.map (rename Fin.succ)) :=
    fun _ v => List.mem_map_of_mem v
  have v := carry e h
  have k := carry e ni
  have z := carry e lawful
  rw [Row.MP.histMap] at v
  rw [Line.rename_number] at k
  rw [renameLaw] at z
  have rep := (a.map e).formulaEntry (σ:=Fin.succ ∘ σ) (g:=g.succ) z k 0
  rw [Row.MP.satAt] at rep
  have w := formulaAtHistory (a.site.map e) k v rep
  exact w.allI.enlarge (max_le le_rfl
    (fit (p:=Row.MP.point (σ 0) (σ 1) g i)
      (by rw [Row.MP.pointDepth]; decide))) le_rfl

end Q5Bounds.Frontend.SetProof.HistoryAgreement.Graph
end
