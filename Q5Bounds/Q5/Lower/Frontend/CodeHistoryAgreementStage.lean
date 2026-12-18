import Q5Bounds.Q5.Lower.Frontend.CodeHistoryAgreementRewrite

/-! # Using the decoder equations in both prepared response scopes -/
noncomputable section
namespace Q5Bounds.Frontend.SetProof.HistoryAgreement.Graph
open Q5Bounds.Q5.Lower
open LaverWA0 VonNeumannArithmetic
open CodeInduction
open SetArithmetic (rename two three)
open GraphKit (depth depth_and depth_rename depth_ex)
open Strong
open GuardRewrite (Bi lift)
open private Line.rename_and Line.rename_comp Line.rename_number Line.rename_ex Line.rename_or
  from Q5Bounds.Q5.Lower.Frontend.CodeLineTheory
open DecoderLookup (iffF iffDepth numberDepth entryDepth histF stepF matchesF child onlyF readF)
open Source.Forcing (Decoder)
open Source.Forcing.Arithmetic.Test (decoder)
variable {n m d e : Nat} {Γ : List (HF.Formula n)} {p q t : HF.Formula n}
    {Δ : List (HF.Formula m)} {ρ : Fin n → Fin m} {σ : Fin 4 → Fin n} {P : HF.Formula 6}
    {g f a b c x y i j U L s D : Fin n}

open private Prepared.parsedSize from Q5Bounds.Q5.Lower.Frontend.CodePreparedInside

/-- Slot 4 is the actual parsed output code in a prepared history. -/
theorem parsedNumber (Ω : List (HF.Formula 1)) (G : HF.Formula 1) :
    Pf (Prepared.history Ω G) (number 4) 512 := by
  have v : Pf (Prepared.history Ω G)
      (rename (Prepared.shiftSlots 4 3) Prepared.parsed) 0 :=
    get (.tail _ List.mem_cons_self)
  have z : depth (rename (Prepared.shiftSlots 4 3) Prepared.parsed) ≤ 2000 :=
    (depth_rename ..).le.trans Prepared.parsedSize
  rw [Prepared.parsed,Line.rename_and] at v z
  have r := v.right (fit (by omega))
  rw [depth_and,Line.rename_and] at z
  rw [Line.rename_and] at r
  have t := r.left (fit (by omega))
  rw [Line.rename_number] at t
  exact pad t (by decide)

/-- The actual response in Prepared.Stages.comparison supports one full
calculation without any externally supplied numerical guard. -/
theorem responseView (Ω : List (HF.Formula 1)) {G : HF.Formula 1}
    (sm : depth G ≤ 2^245) :
    Pf (Prepared.response :: Prepared.history (background Ω) G)
      (formulaView 0 1 4 5) 150073 := by
  let Γ := Prepared.history (background Ω) G
  have h := (ground Ω sm).formulaEquation (parsedNumber (background Ω) G) 1 5
  have b : Pf (Prepared.response :: Γ) Prepared.response 0 := get List.mem_cons_self
  have e : Prepared.response = Row.MP.sat 0 1 4 5 := by
    rw [Prepared.response,Line.Ground.response,Line.rename_comp,Decoder.four_map,
      Row.MP.satAt]
    rfl
  have y := (congrArg (fun p => Pf (Prepared.response :: Γ) p 0) e).mp b
  have d := formulaViewDepth (0 : Fin 7) 1 4 5
  have k : price (iffF (Row.MP.sat (0 : Fin 7) 1 4 5) (formulaView 0 1 4 5)) ≤ K :=
    fit (by rw [iffDepth,Row.MP.satDepth]; omega)
  exact ap (extra Prepared.response (h.left k)) y

open Source.Forcing.Arithmetic.Test (replay)
open private Line.encoded from Q5Bounds.Q5.Lower.Frontend.CodeLineTheory
open private Line.theory_depth from Q5Bounds.Q5.Lower.Frontend.CodeLineDepth

/-- The exact three-binder scope of Line.theoryF, with tag hypothesis
followed by the active row. -/
def tagScope (Γ : List (HF.Formula n)) (D : Fin n) :=
  Children.theoryTag (2 : Fin (n+3)) ::
    rename (Decoder.four D.succ.succ.succ 2 1 0) replay.line :: lift (lift (lift Γ))

theorem tagShape (U D : Fin n) :
    rename (two U D) Line.theoryF = .all (.all (.all
      (.imp (rename (Decoder.four D.succ.succ.succ 2 1 0) replay.line)
        (.imp (Children.theoryTag 2) (Row.MP.sat U.succ.succ.succ D.succ.succ.succ 1 0))))) := by
  rw [Line.theoryF,Line.encoded,rename,rename,rename,rename,rename,Line.rename_comp,
    Line.rename_comp,Line.rename_comp,Decoder.four_map,Decoder.four_map,Row.MP.satAt]
  rfl

theorem activeNumber (h : Pf Γ (rename (Decoder.four D j i x) replay.line) 0) :
    Pf Γ (number i) 512 := by
  have z : depth (rename (Decoder.four D j i x) replay.line) ≤ 800 := by
    rw [depth_rename]
    decide +kernel
  unfold replay at h z
  dsimp only at h z
  rw [Line.rename_and] at h z
  have t := h.right (fit (by omega))
  rw [depth_and,Line.rename_and] at z
  rw [Line.rename_and] at t
  have r := t.left (fit (by omega))
  rw [Line.rename_number] at r
  exact pad r (by decide)

theorem Ground.tagView (a : Ground Γ U) (D : Fin n)
    (proof : Pf (tagScope Γ D)
      (formulaView U.succ.succ.succ D.succ.succ.succ 1 0) d) :
    Pf Γ (rename (two U D) Line.theoryF) (max 150072 d + 17) := by
  have ext : Force.extend (Fin.succ ∘ Fin.succ ∘ Fin.succ) Γ (tagScope Γ D) := by
    intro p hp
    rw [← Line.rename_comp,← Line.rename_comp]
    exact .tail _ (.tail _ (List.mem_map_of_mem (List.mem_map_of_mem (List.mem_map_of_mem hp))))
  have ni : Pf (tagScope Γ D) (number 1) 512 :=
    activeNumber (D:=D.succ.succ.succ) (j:=2) (x:=0) (get (.tail _ List.mem_cons_self))
  have h := (a.map ext).formulaEquation ni D.succ.succ.succ 0
  have z := formulaViewDepth ((Fin.succ ∘ Fin.succ ∘ Fin.succ) U) D.succ.succ.succ 1 0
  have k := h.right (fit (p:=iffF (Row.MP.sat ((Fin.succ ∘ Fin.succ ∘ Fin.succ) U)
    D.succ.succ.succ 1 0) (formulaView ((Fin.succ ∘ Fin.succ ∘ Fin.succ) U)
    D.succ.succ.succ 1 0)) (by rw [iffDepth,Row.MP.satDepth]; omega))
  have c : Pf (tagScope Γ D) (Row.MP.sat U.succ.succ.succ D.succ.succ.succ 1 0)
      (max 150072 d+1) := ap k proof
  have u : depth (rename (two U D) Line.theoryF) ≤ 900 :=
    (depth_rename ..).le.trans Line.theory_depth
  rw [tagShape] at u ⊢
  apply c.impI.impI.allI.allI.allI.enlarge _ le_rfl
  simp only [price,depth,K] at u ⊢
  omega

def comparisonScope (Ω : List (HF.Formula 1)) (G : HF.Formula 1) :=
  formulaView (0 : Fin 7) 1 4 5 :: Prepared.response :: Prepared.history (background Ω) G

private theorem compareCut (a : Pf Γ p 150073) (proof : Pf (p :: Γ) q (Prepared.stageCost - 32))
    (z : depth p ≤ 500) (w : depth q ≤ 2^245) : Pf Γ q Prepared.stageCost := by
  apply (a.cut proof).enlarge _ (by decide)
  simp only [price,depth,K]
  omega

private theorem posBound : depth Prepared.positive ≤ 2^245 := by
  rw [Prepared.positive,depth_rename,Line.Ground.positive,depth_rename]
  apply (Line.ScreenDepth.search_depth MatrixEval.check).trans
  have v := Search.positiveCost
  omega

theorem compareView (Ω : List (HF.Formula 1)) {G : HF.Formula 1}
    (sm : depth G ≤ 2^245)
    (proof : Pf (comparisonScope Ω G) Prepared.positive (Prepared.stageCost - 32)) :
    Pf (Prepared.response :: Prepared.history (background Ω) G) Prepared.positive
      Prepared.stageCost := by
  exact compareCut (responseView Ω sm) proof (formulaViewDepth ..) posBound

/-- The two remaining semantic deductions can now target the expanded views.
The parse and build fields retain their original statements. -/
theorem stagesFromViews (Ω : List (HF.Formula 1)) {G : HF.Formula 1}
    (sm : depth G ≤ 2^245)
    (parse : Pf (Prepared.inputs (background Ω))
      (Prepared.telescope 1 3 Prepared.parsed) Prepared.stageCost)
    (build : Pf (Prepared.numbers (background Ω))
      (Prepared.telescope 4 3 (Prepared.tables G)) Prepared.stageCost)
    (tag : Pf (tagScope (Prepared.history (background Ω) G) 1)
      (formulaView 3 4 1 0) (Prepared.stageCost - 32))
    (comparison : Pf (comparisonScope Ω G) Prepared.positive (Prepared.stageCost - 32)) :
    Prepared.Stages (background Ω) G :=
  ⟨sm,parse,build,pad ((ground Ω sm).tagView 1 tag) (by decide),
    compareView Ω sm comparison⟩

end Q5Bounds.Frontend.SetProof.HistoryAgreement.Graph
end
