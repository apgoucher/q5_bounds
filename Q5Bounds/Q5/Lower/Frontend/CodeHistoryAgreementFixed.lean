import Q5Bounds.Q5.Lower.Frontend.CodeHistoryAgreementPoint

/-! # Strong induction gives the point equations at every internal number -/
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

open Source.Forcing (Decoder)
open Row.MP (hist)

def termTest : HF.Formula 5 := matchesF 3 1 2 4 0
def formulaTest : HF.Formula 5 := Row.MP.point 1 2 3 0

theorem termTestPaid : before termTest ∈ DecoderLookup.tests := by
  have h : before termTest = DecoderLookup.termEq := by
    rw [before,termTest,termMatchesMap]
    rfl
  rw [h]
  exact List.mem_append_right _ (.tail _ (.tail _ (.tail _ (.tail _ List.mem_cons_self))))

theorem formulaTestPaid : before formulaTest ∈ DecoderLookup.tests := by
  have h : before formulaTest = DecoderLookup.formulaEq := by
    rw [before,formulaTest,Row.MP.pointMap,Row.MP.point,Row.MP.stepEq]
    rfl
  rw [h]
  exact List.mem_append_right _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ List.mem_cons_self)))))

theorem termTestAt (σ : Fin 4 → Fin n) (i : Fin n) :
    test termTest σ i = matchesF (σ 2) (σ 0) (σ 1) (σ 3) i := by
  rw [test,termTest,termMatchesMap]
  rfl

theorem formulaTestAt (σ : Fin 4 → Fin n) (i : Fin n) :
    test formulaTest σ i = Row.MP.point (σ 0) (σ 1) (σ 2) i := by
  rw [test,formulaTest,Row.MP.pointMap]
  rfl

def termSlots (σ : Fin 4 → Fin n) (g : Fin n) :=
  Decoder.four (σ 0) (σ 1) (σ 2) g

def formulaSlots (σ : Fin 4 → Fin n) (g : Fin n) :=
  Decoder.four (σ 0) (σ 1) g g

theorem Ground.termProgress (a : Ground Γ (σ 0))
    (lawful : Pf Γ (law (select termRead) (σ 0) g σ) 0) :
    Progressive Γ termTest (termSlots σ g) 132004 := by
  intro m Δ f e i ni old
  rw [beforeAt,termTestAt] at old
  rw [termTestAt]
  have z := carry e lawful
  rw [renameLaw] at z
  exact (a.map e).termPoint (σ:=f ∘ σ) (g:=f g) z ni old

theorem Ground.formulaProgress (a : Ground Γ (σ 0))
    (lawful : Pf Γ (law (select formulaRead) (σ 0) g σ) 0) :
    Progressive Γ formulaTest (formulaSlots σ g) 132004 := by
  intro m Δ f e i ni old
  rw [beforeAt,formulaTestAt] at old
  rw [formulaTestAt]
  have z := carry e lawful
  rw [renameLaw] at z
  exact (a.map e).formulaPoint (σ:=f ∘ σ) (g:=f g) z ni old

theorem Ground.termFixed (a : Ground Γ (σ 0))
    (lawful : Pf Γ (law (select termRead) (σ 0) g σ) 0) (ni : Pf Γ (number i) 512) :
    Pf Γ (matchesF (σ 2) (σ 0) (σ 1) g i) 148588 := by
  obtain ⟨_,h⟩ := a.site.testInputs
  have p : Progressive Γ termTest (termSlots σ g) 132004 := a.termProgress (σ:=σ) (g:=g) lawful
  have v := p.fromRegion a.site.eq a.site.region h termTestPaid ni
  rw [termTestAt] at v
  exact v

theorem Ground.formulaFixed (a : Ground Γ (σ 0))
    (lawful : Pf Γ (law (select formulaRead) (σ 0) g σ) 0) (ni : Pf Γ (number i) 512) :
    Pf Γ (Row.MP.point (σ 0) (σ 1) g i) 148588 := by
  obtain ⟨_,h⟩ := a.site.testInputs
  have p : Progressive Γ formulaTest (formulaSlots σ g) 132004 := a.formulaProgress (σ:=σ) (g:=g) lawful
  have v := p.fromRegion a.site.eq a.site.region h formulaTestPaid ni
  rw [formulaTestAt] at v
  exact v

end Q5Bounds.Frontend.SetProof.HistoryAgreement.Graph
end
