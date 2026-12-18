import Q5Bounds.Q5.Lower.Frontend.CodeSiteChooseSecondLate
import Q5Bounds.Q5.Lower.Frontend.CodeSiteChooseMeet

/-! # Compare the two contributing images in the final mix -/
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

open private Prepared.Bearing.matrixDepth from Q5Bounds.Q5.Lower.Frontend.ForcingBearingGraph
open private Given Given.mk Given.split Given.pf Given.size Given.left Given.right
  from Q5Bounds.Q5.Lower.Frontend.CodeOrderRegular
open private Five.gaps from Q5Bounds.Q5.Lower.Frontend.CodeSiteChooseRight
variable {x' p' y' : Fin n}

private theorem lastArrow (scope : Force.extend f (context (setupTheory Ω)) Γ) :
    Pf Γ (entry (f 10) (f 14) (f 16)) 512 := by
  have a := Given.mk (graphFacts scope).2
    ((depth_rename (graphMap f) Prepared.Bearing.matrix).le.trans
      (Prepared.Bearing.matrixDepth.trans (by decide)))
  have c := Given.right (Given.split (Given.right (Given.split a)))
  have r := Given.left (Given.split c)
  exact pad (Given.pf (Given.right (Given.split (Given.right (Given.split r))))) (by decide)

/-- The remaining local test need not know how the two selected firings arose. -/
def LastTest (Ω : List (HF.Formula 1)) :=
  ∀ {n : Nat} {Γ : List (HF.Formula n)} {f : Fin 19 → Fin n},
    Force.extend f (context (setupTheory Ω)) Γ → Joint.Ordinals.Inputs Γ →
    ∀ g X U V h u q, Second Γ f g X U V h u q → ∀ τ t,
    Pf Γ (.mem τ (f 16)) 0 → Pf Γ (coordinateF τ) 0 →
    Pf Γ (Order.Compose.test g q τ t) 0 →
    ∀ y y' l z,
    Winning Γ g (f 4) (f 0) (f 10) (f 14) (f 16) (f 15) τ t y y' l z →
    Pf Γ (Order.Compose.test g z τ t) (2^245)

private theorem Second.compare (a : Second Γ f g X U V h u q)
    (scope : Force.extend f (context (setupTheory Ω)) Γ)
    (laws : Joint.Ordinals.Inputs Γ) (test : LastTest Ω)
    (lt : Pf Γ (.mem τ (f 16)) 0) (co : Pf Γ (coordinateF τ) 0)
    (hit : Pf Γ (Order.Compose.test g q τ t) 0)
    (l : Active Γ g (f 4) (f 0) (f 15) (f 10) τ t i x p y)
    (r : Active Γ g (f 4) (f 0) (f 15) (f 10) τ t i x' p' y') :
    Pf Γ (.eq x x') (2^245+140+2^232) := by
  have m := tables scope
  have c := (PinBuild.threeCuts laws.ground (graphFacts scope).1 m).1
  have sm := (Five.gaps (j:=graphMap f) (graphFacts scope).1).2
  refine withMeet scope a.chain.top m.a m.b c.big (pad sm (by decide)) (lastArrow scope)
    lt co l r (of_decide_eq_true rfl) ?_
  intro m Δ j e l₀ z win
  have u := carry e co
  have v := carry e hit
  rw [renCoord] at u
  rw [renTest] at v
  have w := test (Force.comp scope e) (laws.map e) _ _ _ _ _ _ _ (a.map e)
    _ _ (carry e lt) u v _ _ _ _ win
  have s : MeetTest Δ (j g) (j (f 16)) (j τ) (j t) (j y) (j y') z := ⟨win.left,win.right,w⟩
  exact s.same (carry e lt) u (l.map e) (r.map e)

theorem Second.late (z : Second Γ f g X U V h u q)
    (scope : Force.extend f (context (setupTheory Ω)) Γ)
    (laws : Joint.Ordinals.Inputs Γ) (test : LastTest Ω)
    (bounds : Joint.Bounds Γ q u (f 15))
    (lt : Pf Γ (.mem τ (f 16)) 0) (co : Pf Γ (coordinateF τ) 0)
    (late : Pf Γ (Force.N (.mem τ (f 15))) 0)
    (hit : Pf Γ (Order.Compose.test g q τ t) 0)
    (l : Pf Γ (fires g q τ t i x) 0) (r : Pf Γ (fires g q τ t i x') 0) :
    Pf Γ (.eq x x') (2^246) := by
  apply pad (d:=2^245+140+2^232+2^155+400+144+2^155+400+144) _ (by decide)
  refine z.openActive bounds lt co late l (of_decide_eq_true rfl) ?_
  intro m Δ j v p y a
  rw [rename]
  have d := carry v co
  rw [renCoord] at d
  refine (z.map v).openActive (bounds.map v) (carry v lt) d (carry v late)
    (i:=j i) (t:=j t) (x:=j x') (carry v r) (of_decide_eq_true rfl) ?_
  intro m' Δ' j' v' p' y' b
  have e := Force.comp v v'
  have c := carry e co
  have h := carry e hit
  rw [renCoord] at c
  rw [renTest] at h
  exact (z.map e).compare (Force.comp scope e) (laws.map e) test
    (carry e lt) c h (a.map v') b

theorem meetsSecondOfLastTest (test : LastTest Ω) : MeetsSecond Ω := by
  intro n Γ f i laws ready paid g X U V h u q z τ t lt co hit j x x' l r
  let P := raw q
  let R := stepF g (f 15) u u
  let E := HF.Formula.mem τ (f 15)
  let L := Force.N E
  have e := Force.comp (Joint.push Γ P) (Joint.push (P :: Γ) R)
  have hq := (z.support i laws paid).1
  have old : Pf (R :: P :: Γ) R 0 := get List.mem_cons_self
  have b := (z.map e).bounds (laws.map e) ⟨get (.tail _ List.mem_cons_self),hq.size⟩ old
  have le := Joint.push (R :: P :: Γ) E
  have ri := Joint.push (R :: P :: Γ) L
  have early := (z.map (Force.comp e le)).early (b.map le) (extra E old)
    (τ:=τ) (t:=t) (i:=j) (x:=x) (x':=x') (get List.mem_cons_self)
    (extra E (extra R (extra P co))) (extra E (extra R (extra P hit)))
    (extra E (extra R (extra P l))) (extra E (extra R (extra P r)))
  have v := Force.comp e ri
  have late := (z.map v).late (Force.comp i v) (laws.map v) test (b.map ri)
    (τ:=τ) (t:=t) (i:=j) (x:=x) (x':=x') (carry v lt)
    (extra L (extra R (extra P co))) (get List.mem_cons_self)
    (extra L (extra R (extra P hit))) (extra L (extra R (extra P l))) (extra L (extra R (extra P r)))
  have a := Joint.byStage (Γ:=R :: P :: Γ) (t:=τ) (a:=f 15)
    (P:=.eq x x') (of_decide_eq_true rfl) early late
  exact pad ((a.inlineProof (extra P (z.oldStep i))).inlineProof hq.pf) (by decide)

end Q5Bounds.Frontend.SetProof.Prepared.Bearing.HeadSite.Five.Mixing
end

