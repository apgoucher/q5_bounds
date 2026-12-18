import Q5Bounds.Q5.Lower.Frontend.CodeSetSearchDepth
import Q5Bounds.Q5.Lower.Frontend.CodeExtractDecision
import Q5Bounds.Q5.Lower.Frontend.CodeForceCongruence

/-! # Moving a forced existential to a checked ground number

The input tuple of names stays fixed through both refinements. Only the
new name needs to be replaced by the check of a ground number.
-/
noncomputable section
namespace Q5Bounds.Frontend.SetProof.Force
open Q5Bounds.Q5.Lower LaverWA0 VonNeumannArithmetic CodeInduction
open SetArithmetic (rename two)
open GraphKit (depth depth_rename depth_and depth_ex)
open private Line.rename_comp from Q5Bounds.Q5.Lower.Frontend.CodeLineTheory
open private Search.numDepth from Q5Bounds.Q5.Lower.Frontend.CodeSetSearchDepth

variable {n r d e : Nat} {Γ : List (HF.Formula n)} {w : Site n} {p x y : Fin n}
    {σ : Fin r → Fin n} {u : HF.Formula (r+1)} {goal : HF.Formula n}

private theorem useCheck (laws : Laws Γ w) (eqs : Congruence Γ w)
    (small : depth u ≤ 2^244) (v : Pf Γ (valid w p) T)
    (names : ∀ i, Pf Γ (named w (σ i)) (T+64)) (live : Pf Γ (named w x) (T+64))
    (checked : Pf Γ (named w y) T) (equal : Pf Γ (tr w p (two x y) (.eq 0 1)) T)
    (h : Pf Γ (tr w p (Fin.cases x σ) u) (2^248)) :
    Pf Γ (tr w p (Fin.cases y σ) u) (2^252) := by
  have valid' := pad v (Nat.le_add_right T 64)
  refine substitute laws eqs (small.trans (by decide)) valid' ?_ ?_ ?_ h
  · intro i
    exact Fin.cases live names i
  · intro i
    exact Fin.cases (pad checked (by omega)) names i
  · intro i
    exact Fin.cases (pad equal (by decide)) (fun j => Congruence.refl eqs valid' (names j)) i

/-- One ground number and its live check name suffice to continue.
All previously given arguments retain their original names. -/
theorem decideSomeNat (o : Preorder Γ w) (laws : Laws Γ w) (eqs : Congruence Γ w)
    (dec : Decisions Γ w) (v : Pf Γ (valid w p) T)
    (names : ∀ i, Pf Γ (named w (σ i)) (T+64))
    (small : depth u ≤ 2^244) (room : price goal + 64 ≤ K)
    (h : Pf Γ (tr w p σ (Search.someNat u)) e)
    (body : ∀ {m : Nat} {Δ : List (HF.Formula m)} {f : Fin n → Fin m},
      extend f Γ Δ → ∀ a y t, Pf Δ (number a) T → Pf Δ (checkAt y a) T →
      Pf Δ (named (w.map f) y) T → Pf Δ (valid (w.map f) t) T →
      Pf Δ (tr (w.map f) t (Fin.cases y (f ∘ σ)) u) (2^252) →
      Pf Δ (rename f goal) d) :
    Pf Γ goal (max (max e d) (2^248) + 256) := by
  have bound : depth (Search.someNat u) ≤ B+4 := by
    have l := Search.numDepth (0 : Fin (r+1))
    rw [Search.someNat,depth_ex,depth_and]
    unfold B
    omega
  apply pad (d:=max (max e (max d (2^248+3)+144)) T + 96) _ (by unfold T; omega)
  apply openSomeNat (d:=max d (2^248+3)+144) o v bound (by omega) h
  intro m Δ f i x q live hq _ num hit
  have pick := Decisions.apply (dec.map i) hq live num
  have cheap : price (rename f goal) + 64 ≤ K := by
    simpa only [price,depth_rename] using room
  apply openDecision (d:=d) cheap pick
  intro l Λ g j a y t ht link ground check namedY equal
  have k := comp i j
  have localLaws : Laws Λ (w.map (g ∘ f)) := laws.map k
  have localEqs : Congruence Λ (w.map (g ∘ f)) := eqs.map k
  have previous := carryValid j hq
  have now := carryTr j hit
  have forced := decisionDown (Laws.map (laws.map i) j) small previous ht link now
  have shift : g ∘ Fin.cases x (f ∘ σ) =
      Fin.cases (g x) ((g ∘ f) ∘ σ) := funext (Fin.cases rfl (fun _ => rfl))
  rw [shift] at forced
  have old : ∀ b, Pf Λ (named (w.map (g ∘ f)) ((g ∘ f) (σ b))) (T+64) :=
    fun b => carry k (names b)
  have live' := carry j live
  have out := useCheck (σ:=(g ∘ f) ∘ σ) localLaws localEqs small ht old live' namedY equal forced
  rw [Line.rename_comp]
  exact body k a y t ground check namedY ht out

end Q5Bounds.Frontend.SetProof.Force
end
