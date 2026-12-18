import Q5Bounds.Q5.Lower.Frontend.CodeSetSpecialise

/-! # Simultaneously filling the formal hypotheses of a deduction

The additional height is the largest height of a supplied proof. Repeated
uses do not multiply that height. Neither variables nor assumptions need
to be mapped injectively. -/
namespace Q5Bounds.Frontend.SetProof
open Q5Bounds.Q5.Lower
open LaverWA0
open SetArithmetic (rename)
open GraphKit (depth depth_rename)
open private CodeInduction.Line.rename_comp from Q5Bounds.Q5.Lower.Frontend.CodeLineTheory
open private renameId from Q5Bounds.Q5.Lower.Frontend.CodeSetBlock
variable {n m k e r d : Nat} {Γ : List (HF.Formula n)} {Δ : List (HF.Formula m)}
    {u : HF.Formula n} {f : Fin n → Fin m}

private theorem priceMove (u : HF.Formula n) (f : Fin n → Fin m) :
    price (rename f u) = price u := by rw [price,depth_rename,price]

theorem Deriv.supply (a : Deriv Γ u r d) (room : r ≤ k)
    (provide : ∀ z ∈ Γ, Deriv Δ (rename f z) k e) :
    Deriv Δ (rename f u) k (e+d) := by
  induction a generalizing m with
  | hyp i => exact provide _ i
  | @impI n Γ p q r d a ih =>
    have body := ih (Δ:=rename f p :: Δ) (f:=f) (max_le_iff.mp room).1 (by
      intro z hz
      rcases List.mem_cons.mp hz with rfl | hz
      · exact (Deriv.hyp List.mem_cons_self).enlarge (Nat.zero_le _) (Nat.zero_le _)
      · exact (provide z hz).weaken fun _ i => .tail _ i)
    have bound := (priceMove (p.imp q) f).le.trans (max_le_iff.mp room).2
    exact body.impI.enlarge (max_le le_rfl bound) (by omega)
  | mp _ _ ih jh =>
    have b := ih (max_le_iff.mp room).1 provide
    rw [rename] at b
    exact (b.mp (jh (max_le_iff.mp room).2 provide)).enlarge (max_le le_rfl le_rfl) (by omega)
  | @classical n Γ p _ _ _ ih =>
    have b := ih (max_le_iff.mp room).1 provide
    have bound := (priceMove p f).le.trans (max_le_iff.mp room).2
    exact b.classical.enlarge (max_le le_rfl bound) (by omega)
  | @allI n Γ p _ _ _ ih =>
    let g : Fin (n+1) → Fin (m+1) := Fin.cases 0 (Fin.succ ∘ f)
    have b := ih (Δ:=Δ.map (rename Fin.succ)) (f:=g) (max_le_iff.mp room).1 (by
      intro z hz
      obtain ⟨v,hv,rfl⟩ := List.mem_map.mp hz
      have s := (provide _ hv).subst Fin.succ
      rw [CodeInduction.Line.rename_comp] at s ⊢
      exact s)
    have bound := (priceMove (.all p) f).le.trans (max_le_iff.mp room).2
    exact (b.allI (Δ:=Δ)).enlarge (max_le le_rfl bound) (by omega)
  | @allE n Γ p _ _ _ i ih =>
    have b := (ih (max_le_iff.mp room).1 provide).specialise (f i) (max_le_iff.mp room).2
    rw [CodeInduction.Line.rename_comp,
      show f ∘ atSlot i = Fin.cases (f i) f from funext (Fin.cases rfl fun _ => rfl)]
    exact b.enlarge le_rfl (by omega)
  | subst _ σ ih =>
    rw [CodeInduction.Line.rename_comp]
    apply ih room
    intro z hz
    have b := provide _ (List.mem_map_of_mem (f:=rename σ) hz)
    rwa [CodeInduction.Line.rename_comp] at b
  | weaken _ incl ih => exact ih room fun z hz => provide z (incl z hz)
  | enlarge _ rk ht ih =>
    exact (ih (rk.trans room) provide).enlarge le_rfl (Nat.add_le_add_left ht e)

theorem Deriv.supplyAll {Θ : List (HF.Formula n)} (a : Deriv Γ u r d) (room : r ≤ k)
    (provide : ∀ z ∈ Γ, Deriv Θ z k e) : Deriv Θ u k (e+d) := by
  rw [← renameId u]
  apply a.supply room
  intro v hv
  rw [renameId]
  exact provide _ hv

/-- Inline a proof of the first hypothesis without constructing an
implication whose rank would have to include both formulas. -/
theorem Deriv.inlineProof {v : HF.Formula n} (a : Deriv (v :: Γ) u k d)
    (p : Deriv Γ v k e) : Deriv Γ u k (e+d) := by
  apply a.supplyAll le_rfl
  intro z hz
  rcases List.mem_cons.mp hz with rfl | hz
  · exact p
  · exact (Deriv.hyp hz).enlarge (Nat.zero_le _) (Nat.zero_le _)

end Q5Bounds.Frontend.SetProof
