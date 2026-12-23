import Q5Bounds.Q5.Lower.Frontend.CodeSiteChooseSecondHead

/-! Read a newly inserted row above the earlier cut. -/
noncomputable section
namespace Q5Bounds.Frontend.SetProof.Prepared.Bearing.HeadSite.Five.Mixing
open Q5Bounds.Q5.Lower
open LaverWA0 VonNeumannArithmetic
open CodeInduction CodeInduction.ForcedFinish
open SetArithmetic (rename)
open GraphKit
open Force (Pf get carry pad ap)
open Q5Bounds.Frontend.SetProof.Order
open Order.Compose
variable {n m d : Nat} {Γ : List (HF.Formula n)} {Δ : List (HF.Formula m)}
  {Ω : List (HF.Formula 1)} {f : Fin 19 → Fin n} {b x c L N : Fin n}

open Q5Bounds.Choice.SetForcing.Term (rowF)
open Q5Bounds.Frontend.SetProof.Decide
variable {M V H B D η e w τ i p y a δ T g t ρ U C : Fin n} {Q : HF.Formula n}

open GraphKit.Orders (coordinateF)
variable {X h u q : Fin n}

private theorem lateRow (E : EqEnv Γ) (h : Pf Γ (spec M V H B D η e) 0)
    (lim : Joint.Bounds Γ M H η) (co : Pf Γ (coordinateF τ) 0)
    (notEarly : Pf Γ (Force.N (.mem τ η)) 0)
    (w₀ : Pf Γ (.mem w M) 24) (r : Pf Γ (rowF w τ i x b) 24)
    (sz : depth Q ≤ 430)
    (use : ∀ {m} {Δ : List (HF.Formula m)} {j : Fin n → Fin m}, Force.extend j Γ Δ →
      ∀ p y a, Guard Δ (j B) (j D) (j η) (j e) (j w) p y (j τ) (j i) (j x) a (j b) 12500 →
        Pf Δ (rename j Q) d) : Pf Γ Q (d+2^155+400) := by
  let P := fresh B D η e w
  let R := HF.Formula.mem w H
  have no : Pf (R :: Γ) .bot (2^155+1) :=
    ap (extra R notEarly) (lim.late (Joint.push Γ R) w τ i x b
      (extra R co) (get List.mem_cons_self) (extra R r))
  have new : Pf (P :: Γ) Q (d+339) := by
    refine withFresh (B:=B) (D:=D) (η:=η) (e:=e) (w:=w)
      (get List.mem_cons_self) sz ?_
    intro m Δ f v p y τ' i' x' a b' data
    have j := Force.comp (Joint.push Γ P) v
    exact use j p y a (data.atTrigger (E.map j) (carry j r))
  have u : Hit Γ (orF (.mem w H) P) (max 26 24+25) := read h w₀
  exact pad (Graph.casesOr u sz (Greatest.Permutation.Switch.fromFalse no sz) new)
    (by omega)

end Q5Bounds.Frontend.SetProof.Prepared.Bearing.HeadSite.Five.Mixing
end

