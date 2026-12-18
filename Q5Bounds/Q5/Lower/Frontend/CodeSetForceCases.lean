import Q5Bounds.Q5.Lower.Frontend.CodeSetForceDense

/-! # Distributing double negation over universal elimination and application -/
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

theorem allNN {u : HF.Formula (r+1)}
    (laws : Laws Γ w) (live : Pf Γ (valid w p) T)
    (small : depth (.all u) ≤ B)
    (h : Pf Γ (tr w p σ (N (N (.all u)))) T) :
    Pf (binder Γ w)
      (tr (w.map Fin.succ) p.succ (Fin.cases 0 (Fin.succ ∘ σ)) (N (N u))) (T+38) := by
  have ι := intoBinder Γ w
  have hu : depth u ≤ B+1 := by rw [depth] at small; omega
  refine pad (mapNN (d:=T+3) (laws.map ι) (carryValid ι live)
    (a:=.all u) (b:=u) (τ:=Fin.cases 0 (Fin.succ ∘ σ)) (by omega) hu (carryTr ι h) ?_)
    (by omega)
  intro m Δ f j x _ _ hx
  have E : f ∘ Fin.cases 0 (Fin.succ ∘ σ) = Fin.cases (f 0) (f ∘ Fin.succ ∘ σ) :=
    funext (Fin.cases rfl fun _ => rfl)
  rw [E]
  have member := carry j (topName Γ w)
  exact pad (allE (x:=f 0) (by omega) hx member) (by omega)

/-- At a fresh condition forcing the antecedent, pull that antecedent
further down before applying the implication. -/
theorem impNN (laws : Laws Γ w) (live : Pf Γ (valid w p) T)
    (small : depth (.imp a b) ≤ B)
    (h : Pf Γ (tr w p σ (N (N (.imp a b)))) T) :
    Pf (below Γ w p σ a)
      (tr (w.map Fin.succ) 0 (Fin.succ ∘ σ) (N (N b))) (T+9*depth (.imp a b)+80) := by
  have ι := intoBelow Γ w p σ a
  have v := topValid Γ w p σ a
  have hb : depth b ≤ B+1 := by rw [depth] at small; omega
  have ha : depth a ≤ B+3 := by rw [depth] at small; omega
  have nn : depth (N (N (.imp a b))) ≤ B+3 := by simp only [depth] at small ⊢; omega
  have atQ := down (laws.map ι) nn (carryValid ι live) v
    (pad (topEdge Γ w p σ a) (by omega)) (carryTr ι h)
  refine pad (mapNN (d:=T+9*depth a+25) (laws.map ι) v (a:=.imp a b) (b:=b)
    (τ:=Fin.succ ∘ σ) (by omega) hb atQ ?_) (by simp only [depth] at *; omega)
  intro m Δ f j x vx link funX
  have premise := carryTr j (topForced Γ w p σ a)
  have v' := carryValid j v
  have ante := down (laws.map (comp ι j)) ha v' vx link premise
  have refl := self (laws.map (comp ι j)) vx
  exact pad (mp (by omega) funX (pad vx (by omega : T ≤ max T T + 9*depth a + 20))
    (pad refl (by omega)) ante) (by omega)

end Q5Bounds.Frontend.SetProof.Force
end
