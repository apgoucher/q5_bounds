import Q5Bounds.Q5.Lower.Frontend.CodeHistoryAgreementEnd

/-! # Calculating at a temporary graph by opening the history witness -/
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

variable {A B : HF.Formula (n+1)}

/-- The old graph is the witness for the reverse direction. Only the forward
direction opens the temporary history and compares the two steps. -/
theorem atHistory (g : Fin n) (h : Pf Γ (rename (atSlot g) A) 51)
    (step : rename (atSlot g) B = p)
    (rep : Pf Γ (iffF q (ex (andF A B))) 8400)
    (size : depth (ex (andF A B)) ≤ 500) (sq : depth q ≤ 500)
    (cmp : Pf (andF A B :: Γ.map (rename Fin.succ)) A 51 →
      Pf (andF A B :: Γ.map (rename Fin.succ)) (iffF B (rename Fin.succ p)) 131123) :
    Pf Γ (iffF q p) 132000 := by
  have sp : depth p = depth B := by rw [← step,depth_rename]
  have k : price (iffF q (ex (andF A B))) ≤ K := fit (by rw [iffDepth]; omega)
  have z := room (size.trans (by decide))
  rw [depth_ex,depth_and] at size
  let Δ := andF A B :: Γ.map (rename Fin.succ)
  have ab : Pf Δ (andF A B) 0 := get List.mem_cons_self
  have w := fit (p:=andF A B) (by rw [depth_and]; omega)
  have e := (cmp (pad (ab.left w) (by decide))).left
    (fit (p:=iffF B (rename Fin.succ p)) (by rw [iffDepth,depth_rename]; omega))
  have r := ap e (ab.right w)
  have l : Pf Γ (.imp q p) 131198 := by
    have read := ap (extra q (rep.left k)) (get (d:=0) List.mem_cons_self)
    have v : Pf (andF A B :: (q :: Γ).map (rename Fin.succ)) (rename Fin.succ p) 131148 := by
      apply r.weaken
      intro a ha
      rcases List.mem_cons.mp ha with rfl|ha
      · exact List.mem_cons_self
      · exact .tail _ (.tail _ ha)
    exact (read.exE (q:=p) v z (room (by omega))).impI.enlarge
      (max_le le_rfl (fit (by rw [depth]; omega))) le_rfl
  have b : Pf (p :: Γ) (ex (andF A B)) 87 := by
    apply Deriv.exI (p:=andF A B) g _ (fit (by rw [depth_ex,depth_and]; omega))
    rw [Line.rename_and,step]
    exact (extra p h).andI (get (d:=0) List.mem_cons_self)
      (fit (by rw [depth_and,depth_rename]; omega))
  have u : Pf Γ (.imp p q) 8427 :=
    (ap (extra p (rep.right k)) b).impI.enlarge
      (max_le le_rfl (fit (by rw [depth]; omega))) le_rfl
  exact pad (l.andI u (fit (by simp only [depth_and,depth]; omega))) (by decide)

end Q5Bounds.Frontend.SetProof.HistoryAgreement.Graph
end
