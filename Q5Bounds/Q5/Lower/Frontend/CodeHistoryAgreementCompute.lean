import Q5Bounds.Q5.Lower.Frontend.CodeHistoryAgreementFixed

/-! # Passing directly between readings and steps on the fixed graph -/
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

theorem commonEntry (l : Pf Γ (iffF t p) 8400) (r : Pf Γ (iffF t q) 148590)
    (st : depth t ≤ 500) (sp : depth p ≤ 500) (sq : depth q ≤ 500) :
    Pf Γ (iffF p q) 149000 := by
  have h : price (iffF t p) ≤ K := fit (by rw [iffDepth]; omega)
  have k : price (iffF t q) ≤ K := fit (by rw [iffDepth]; omega)
  have x := ap (extra p (l.right h)) (get (d:=0) List.mem_cons_self)
  have y := ap (extra q (r.right k)) (get (d:=0) List.mem_cons_self)
  have a : Pf Γ (.imp p q) 148617 :=
    (ap (extra p (r.left k)) x).impI.enlarge (max_le le_rfl (fit (by rw [depth]; omega))) le_rfl
  have b : Pf Γ (.imp q p) 148618 :=
    (ap (extra q (l.left h)) y).impI.enlarge (max_le le_rfl (fit (by rw [depth]; omega))) le_rfl
  exact pad (a.andI b (fit (by simp only [depth_and,depth]; omega))) (by decide)

theorem Ground.termCompute (a : Ground Γ (σ 0))
    (lawful : Pf Γ (law (select termRead) (σ 0) g σ) 0) (ni : Pf Γ (number i) 512)
    (x : Fin n) :
    Pf Γ (iffF (DecoderLookup.readF (σ 2) (σ 0) (σ 1) i x)
      (stepF (σ 2) (σ 0) (σ 1) g i x)) 149000 := by
  have v := a.termFixed (σ:=σ) (g:=g) lawful ni
  have r := (v.allE x).enlarge (max_le le_rfl
    (fit (p:=matchesF (σ 2) (σ 0) (σ 1) g i) (by rw [DecoderLookup.matchesDepth]; decide))) le_rfl
  simp only [iffF,Line.rename_and,rename,Order.renameEntry,renameTerm] at r
  exact commonEntry (a.termEntry (σ:=σ) (g:=g) lawful ni x) r (of_decide_eq_true rfl)
    ((DecoderLookup.readDepth ..).le.trans (by decide))
    ((DecoderLookup.stepDepth ..).le.trans (by decide))

theorem Ground.formulaCompute (a : Ground Γ (σ 0))
    (lawful : Pf Γ (law (select formulaRead) (σ 0) g σ) 0) (ni : Pf Γ (number i) 512)
    (x : Fin n) :
    Pf Γ (iffF (Row.MP.sat (σ 0) (σ 1) i x) (Row.MP.step (σ 0) (σ 1) g i x)) 149000 := by
  have v := a.formulaFixed (σ:=σ) (g:=g) lawful ni
  have r := Row.MP.atEntry v x
  have l := a.formulaEntry (σ:=σ) (g:=g) lawful ni x
  rw [Row.MP.satAt] at l
  exact commonEntry l r (of_decide_eq_true rfl)
    ((Row.MP.satDepth ..).le.trans (by decide))
    ((Row.MP.stepDepth ..).le.trans (by decide))

end Q5Bounds.Frontend.SetProof.HistoryAgreement.Graph
end
