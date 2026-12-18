import Q5Bounds.Q5.Lower.Frontend.CodeSetForceDown

/-! # Eliminating double negation at a condition -/
noncomputable section
namespace Q5Bounds.Frontend.SetProof.Force
open Q5Bounds.Q5.Lower
open LaverWA0 VonNeumannArithmetic
open CodeInduction CodeInduction.ForcedFinish
open Q5Bounds.Choice.SetForcing
open Superhuge.GroundTransfer
open SetArithmetic (rename two three)
open GraphKit (depth depth_rename)

variable {n m r s d e k : Nat} {Γ : List (HF.Formula n)}
    {Δ : List (HF.Formula m)} {a b : HF.Formula r}
    {p q : Fin n} {σ : Fin r → Fin n}
variable {w : Site n}

/-- Any implication which works at every stronger condition sends
double negations to double negations. The input and output may use
different lists of name slots. -/
theorem mapNN {b : HF.Formula s} {τ : Fin s → Fin n}
    (laws : Laws Γ w) (live : Pf Γ (valid w p) T)
    (ha : depth a ≤ B+1) (hb : depth b ≤ B+1)
    (h : Pf Γ (tr w p σ (N (N a))) e)
    (transform : ∀ {m : Nat} {Δ : List (HF.Formula m)} {f : Fin n → Fin m},
      extend f Γ Δ → ∀ x, Pf Δ (valid (w.map f) x) T →
      Pf Δ (edge (w.map f) x (f p)) (T+5) →
      Pf Δ (tr (w.map f) x (f ∘ σ) a) T →
      Pf Δ (tr (w.map f) x (f ∘ τ) b) d) :
    Pf Γ (tr w p τ (N (N b))) (max (max d T) e + 35) := by
  have ra : depth (N a) ≤ B+2 := by simp only [depth]; omega
  have rb : depth (N b) ≤ B+2 := by simp only [depth]; omega
  have ra' : depth (N (N a)) ≤ B+3 := by simp only [depth] at *; omega
  have rb' : depth (N (N b)) ≤ B+4 := by simp only [depth] at *; omega
  let w' := w.map Fin.succ
  let Γ' := below Γ w p τ (N b)
  have ι := intoBelow Γ w p τ (N b)
  have j := intoBelow Γ' w' 0 (Fin.succ ∘ σ) a
  have v := topValid Γ' w' 0 (Fin.succ ∘ σ) a
  have older := carryValid j (topValid Γ w p τ (N b))
  have before := carryEdge j (topEdge Γ w p τ (N b))
  have link := join (laws.map (comp ι j)) (carryValid (comp ι j) live)
    older v
    (topEdge Γ' w' 0 (Fin.succ ∘ σ) a) before
  have hit := transform (comp ι j) _ v link (topForced Γ' w' 0 (Fin.succ ∘ σ) a)
  have clash := mp (a:=b) (b:=.bot) (show depth (N b) ≤ B+4 by omega)
    (carryTr j (topForced Γ w p τ (N b))) (pad v (le_max_right d T))
    (pad (topEdge Γ' w' 0 (Fin.succ ∘ σ) a) (le_max_right d T))
    (pad hit (le_max_left d T))
  have deny := impI (a:=a) (b:=.bot) (σ:=Fin.succ ∘ σ) (p:=0) (w:=w') (Γ:=Γ')
    (show depth (N a) ≤ B+4 by omega) clash
  have contradiction := mp (a:=N a) (b:=.bot) (show depth (N (N a)) ≤ B+4 by omega)
    (carryTr ι h) (pad (topValid Γ w p τ (N b)) (by omega : T ≤ max T (max d T)+5+10))
    (pad (topEdge Γ w p τ (N b)) (by omega)) deny
  exact pad (impI (a:=N b) (b:=.bot) (σ:=τ) (p:=p) (w:=w) (Γ:=Γ) rb' contradiction)
    (by omega)

end Q5Bounds.Frontend.SetProof.Force
end
