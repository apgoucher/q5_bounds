import Q5Bounds.Q5.Lower.Frontend.CodeSiteChooseSecondOld

/-! # Outside the old head every firing comes from a fresh row -/
noncomputable section
namespace Q5Bounds.Frontend.SetProof.Prepared.Bearing.HeadSite.Five.Mixing
open Q5Bounds.Q5.Lower
open LaverWA0 VonNeumannArithmetic
open CodeInduction CodeInduction.ForcedFinish
open SetArithmetic (rename two three)
open GraphKit
open Force (Pf get carry pad ap)
open private Line.rename_comp Line.rename_and Line.rename_ex Line.rename_number
  from Q5Bounds.Q5.Lower.Frontend.CodeLineTheory
open Q5Bounds.Frontend.SetProof.Order
open Order.Compose
open Q5Bounds.Theory (ordinalFormula)
variable {n m d : Nat} {Γ : List (HF.Formula n)} {Δ : List (HF.Formula m)}
  {Ω : List (HF.Formula 1)} {f : Fin 19 → Fin n} {b x c L N : Fin n}

open Q5Bounds.Choice.SetForcing.Term (rowF hasF unionF)
open Q5Bounds.Choice.SetForcing.Certificate (tripleF)
open GraphKit.Orders (stepF dep_fire inLevelF cutF dep_cut)
open Q5Bounds.Frontend.SetProof.Decide
open private Q5Bounds.Choice.SetForcing.Term.fireF from Q5Bounds.Choice.TermTest
local notation "fires" => Q5Bounds.Choice.SetForcing.Term.fireF
variable {M V H B D η e w τ i p y a δ T g t ρ U C : Fin n} {Q : HF.Formula n}

open GraphKit.Orders (dep_con coordinateF)
open Q5Bounds.Choice.SetForcing.Term (consistentF)
open GroundRules (Ready)
open private Five.registeredClosed from Q5Bounds.Q5.Lower.Frontend.CodeSiteChooseFour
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

theorem Second.openActive (z : Second Γ f g X U V h u q)
    (bounds : Joint.Bounds Γ q u (f 15)) (lt : Pf Γ (.mem τ (f 16)) 0)
    (co : Pf Γ (coordinateF τ) 0) (late : Pf Γ (Force.N (.mem τ (f 15))) 0)
    (hit : Pf Γ (fires g q τ t i x) 0) (sz : depth Q ≤ 430)
    (use : ∀ {m} {Δ : List (HF.Formula m)} {j : Fin n → Fin m},
      Force.extend j Γ Δ → ∀ p y,
      Active Δ (j g) (j (f 4)) (j (f 0)) (j (f 15)) (j (f 10)) (j τ) (j t) (j i) (j x) p y →
      Pf Δ (rename j Q) d) : Pf Γ Q (d+2^155+400+144) := by
  refine openFiring hit sz ?_
  intro m Δ j v w b hw row r
  have a := z.map v
  have c := carry v co
  rw [renCoord] at c
  have sm : depth (rename j Q) ≤ 430 := by rw [depth_rename]; exact sz
  refine lateRow a.chain.top.ground.equality a.next (bounds.map v) c (carry v late) hw row sm ?_
  intro m' Δ' j' v' p y a' k
  rw [Line.rename_comp]
  have l := Force.comp v v'
  exact use l p y (k.active ((z.map l).chain.top) (carry l lt) (carry v' r))

end Q5Bounds.Frontend.SetProof.Prepared.Bearing.HeadSite.Five.Mixing
end

