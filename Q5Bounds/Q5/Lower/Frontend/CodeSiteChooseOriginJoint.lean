import Q5Bounds.Q5.Lower.Frontend.CodeSiteChooseOriginActive

/-! Compare two active images at a single lower test. Once a common
image passes that test, both refinement clauses can be read there.
Constructing a union with the test condition is unnecessary. -/
noncomputable section
namespace Q5Bounds.Frontend.SetProof.Prepared.Bearing.HeadSite.Five.Mixing
open Q5Bounds.Q5.Lower
open LaverWA0 VonNeumannArithmetic
open CodeInduction CodeInduction.ForcedFinish
open SetArithmetic (rename two three)
open GraphKit
open Force
open private Line.rename_comp Line.rename_and Line.rename_ex Line.rename_number
  from Q5Bounds.Q5.Lower.Frontend.CodeLineTheory
open Q5Bounds.Frontend.SetProof.Order
open Order.Compose
open Q5Bounds.Theory (ordinalFormula)
variable {n m d : Nat} {Γ : List (HF.Formula n)} {Δ : List (HF.Formula m)}
  {Ω : List (HF.Formula 1)} {f : Fin 19 → Fin n} {b x c L N : Fin n}

open Q5Bounds.Choice.SetForcing.Term (rowF hasF unionF)
open GraphKit.Orders (regularF cutF inLevelF dep_in dep_cut)
variable {M V H B D η e w τ i p y a : Fin n}
open GraphKit.Orders (relationF stepF dep_relation dep_step dep_triple)
open Decide PinBuild
open GroundRules (Rule Ready)
open private renameId from Q5Bounds.Q5.Lower.Frontend.CodeSetBlock
variable {s t X Y U v k g : Fin n} {Q : HF.Formula n}

open Q5Bounds.Choice.SetForcing.Certificate (tripleF)
open Q5Bounds.Choice.SetForcing.Term (consistentF)
open private Q5Bounds.Choice.SetForcing.Term.fireF from Q5Bounds.Choice.TermTest
local notation "fires" => Q5Bounds.Choice.SetForcing.Term.fireF
open GraphKit.Orders (dep_fire dep_con coordinateF)
open Greatest.Permutation (Row openRow)
variable {δ r z τ' i' x' b' j k' l h : Fin n}
variable {u y' p' : Fin n}

structure MeetTest (Γ : List (HF.Formula n)) (g δ τ t y y' z : Fin n) : Prop where
  left : Pf Γ (stepF g δ z y) (2^245)
  right : Pf Γ (stepF g δ z y') (2^245)
  test : Pf Γ (Order.Compose.test g z τ t) (2^245)

theorem MeetTest.same (m : MeetTest Γ g δ τ t y y' z)
    (lt : Pf Γ (.mem τ δ) 0) (coord : Pf Γ (coordinateF τ) 0)
    (l : Active Γ g B D η e τ t i x p y)
    (r : Active Γ g B D η e τ t i x' p' y') :
    Pf Γ (.eq x x') (2^245+140) := by
  have a := evalAt m.left lt coord m.test
  have b := evalAt m.right lt coord m.test
  have u := Joint.retain a l.firing
  have v := Joint.retain b r.firing
  have w := ((Hit.mk a (Order.Compose.small (dep_con ..))).atSlot i).atSlot x
  exact pad (((w.left.ap u).atSlot x').ap v).pf (by decide)

/-- The only local obligation for uniqueness. The higher-rank steps
are read on graph images. The unverified mixed condition is used only
in the lower test. -/
def Meeting (Γ : List (HF.Formula n)) (f : Fin 19 → Fin n) (g u τ t : Fin n) :=
  ∀ {m} {Δ : List (HF.Formula m)} {j : Fin n → Fin m}, Force.extend j Γ Δ →
    ∀ i x x' p y p' y',
      Active Δ (j g) (j (f 8)) (j (f 2)) (j (f 13)) (j (f 10)) (j τ) (j t) i x p y →
      Active Δ (j g) (j (f 8)) (j (f 2)) (j (f 13)) (j (f 10)) (j τ) (j t) i x' p' y' →
      Pf Δ (Order.Compose.test (j g) (j u) (j τ) (j t)) 0 →
      (∀ {v} {Ξ : List (HF.Formula v)} {a : Fin m → Fin v}, Force.extend a Δ Ξ →
        ∀ z, MeetTest Ξ (a (j g)) (a (j (f 15))) (a (j τ)) (a (j t)) (a y) (a y') z →
          Pf Ξ (.eq (a x) (a x')) (2^245+140)) →
      Pf Δ (.eq x x') (2^247)

theorem First.same (z : First Γ f g X U V h u)
    (lt : Pf Γ (.mem τ (f 15)) 0) (coord : Pf Γ (coordinateF τ) 0)
    (h₀ : Pf Γ (Order.Compose.test g u τ t) 0) (meet : Meeting Γ f g u τ t)
    (l : Pf Γ (fires g u τ t i x) 0) (r : Pf Γ (fires g u τ t i x') 0) :
    Pf Γ (.eq x x') (2^247+1088) := by
  have E := z.chain.middle.ground.equality
  refine z.openActive (d:=2^247+544) E lt l (of_decide_eq_true rfl) ?_
  intro m Δ j v p y a
  rw [rename]
  refine (z.map v).openActive (d:=2^247) (E.map v) (carry v lt)
    (i:=j i) (t:=j t) (x:=j x') (carry v r) (of_decide_eq_true rfl) ?_
  intro m' Δ' j' v' p' y' b
  have vv := Force.comp v v'
  have test := carry vv h₀
  rw [renTest] at test
  refine meet vv (j' (j i)) (j' (j x)) (j' (j x')) (j' p) (j' y) p' y' (a.map v') b test ?_
  intro m'' Δ'' j'' v'' Y h
  have ext := Force.comp vv v''
  have c := carry ext coord
  rw [renCoord] at c
  exact h.same (carry ext lt) c (a.map (Force.comp v' v'')) (b.map v'')

end Q5Bounds.Frontend.SetProof.Prepared.Bearing.HeadSite.Five.Mixing
end
