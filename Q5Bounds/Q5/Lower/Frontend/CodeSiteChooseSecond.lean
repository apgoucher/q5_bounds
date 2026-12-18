import Q5Bounds.Q5.Lower.Frontend.CodeSiteChooseOriginFirst

/-! # The second mixed condition needs agreement of firings and the two triggers

Both the retained and the new part of the mixed set are present here.
The common support bound, rank and all row typings come from Second.support;
the trigger proof can use the resulting step before proving either law.
-/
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

def MeetsSecond (Ω : List (HF.Formula 1)) :=
  ∀ {n : Nat} {Γ : List (HF.Formula n)} {f : Fin 19 → Fin n},
    Force.extend f (context (setupTheory Ω)) Γ →
    Joint.Ordinals.Inputs Γ → Ready Γ rules → Ready Γ Collect.rules →
    ∀ g X U V h u q, Second Γ f g X U V h u q → ∀ τ t,
      Pf Γ (.mem τ (f 16)) 0 → Pf Γ (coordinateF τ) 0 →
      Pf Γ (Order.Compose.test g q τ t) 0 → ∀ i x x',
        Pf Γ (fires g q τ t i x) 0 → Pf Γ (fires g q τ t i x') 0 →
        Pf Γ (.eq x x') (2^247+1088)

def AnswersSecond (Ω : List (HF.Formula 1)) :=
  ∀ {n : Nat} {Γ : List (HF.Formula n)} {f : Fin 19 → Fin n},
    Force.extend f (context (setupTheory Ω)) Γ →
    Joint.Ordinals.Inputs Γ → Ready Γ rules → Ready Γ Collect.rules →
    ∀ g X U V h u q, Second Γ f g X U V h u q →
      Pf Γ (stepF g (f 16) q q) (2^249) → Pf Γ (answered f u q) (2^249)

theorem Second.consistent (z : Second Γ f g X U V h u q)
    (scope : Force.extend f (context (setupTheory Ω)) Γ)
    (laws : Joint.Ordinals.Inputs Γ) (ready : Ready Γ rules) (paid : Ready Γ Collect.rules)
    (meet : MeetsSecond Ω) (lt : Pf Γ (.mem τ (f 16)) 0) (coord : Pf Γ (coordinateF τ) 0)
    (test : Pf Γ (Order.Compose.test g q τ t) 0) : Pf Γ (consistentF g q q τ t) (2^248) := by
  let P := fires g.succ.succ q.succ.succ τ.succ.succ t.succ.succ 1 0
  let R := fires g.succ.succ.succ q.succ.succ.succ τ.succ.succ.succ t.succ.succ.succ 2 0
  let Θ := (Γ.map (rename Fin.succ)).map (rename Fin.succ)
  let v := Force.comp (Order.Compose.up Γ) (Order.Compose.up _)
  let k := Force.comp (Force.comp v (Joint.push Θ P)) (added R (P :: Θ))
  have c := carry k coord
  have a := carry k test
  rw [renCoord] at c
  rw [renTest] at a
  have p : Pf (P :: Θ) P 0 := get List.mem_cons_self
  have r := meet (Force.comp scope k) (laws.map k) (ready.map k) (paid.map k)
    _ _ _ _ _ _ _ (z.map k) _ _ (carry k lt) c a 2 1 0
    (carry (added R (P :: Θ)) p) (get List.mem_cons_self)
  exact pad (((done r).imp.all.imp.leftRight (done p).imp).all.all
    (Order.Compose.small (dep_con g q q τ t))) (by decide)

theorem secondValidOfMeeting (paid : ∀ r ∈ Collect.rules, closedAtInput r.sentence ∈ Ω)
    (meet : MeetsSecond Ω) (trigger : AnswersSecond Ω) : SecondValid Ω := by
  intro n Γ f i l a g X U V h u q z
  have c : Ready Γ Collect.rules := fun r hr =>
    Five.registeredClosed i (setupKept (paid r hr))
  have step : Pf Γ (stepF g (f 16) q q) (2^249) := by
    obtain ⟨r,rank⟩ := z.support i l c
    apply pad (d:=2^248+86) _ (by decide)
    refine Order.Compose.build (d:=2^248) (pad rank (by decide))
      (pad rank (by decide)) (pad r.pf (by decide)) ?_
    intro m Δ j v τ t lt coord test
    exact (z.map v).consistent (Force.comp i v) (l.map v) (a.map v) (c.map v)
      meet lt coord test
  exact ⟨step,trigger i l a c g X U V h u q z step⟩

end Q5Bounds.Frontend.SetProof.Prepared.Bearing.HeadSite.Five.Mixing
end
