import Q5Bounds.Q5.Lower.Frontend.ForcingCrossHistory

/-! # Both comparisons on the high history -/

noncomputable section
namespace Q5Bounds.Frontend.SetProof.Order.Compose.Joint.Ordinals
open Q5Bounds.Q5.Lower
open LaverWA0 VonNeumannArithmetic
open CodeInduction CodeInduction.ForcedFinish
open GraphKit (depth depth_rename depth_and depth_ex)
open Force (Pf K get ap pad carry comp T)
open SetArithmetic (rename two three)
open private Line.rename_and Line.rename_ex Line.rename_comp from Q5Bounds.Q5.Lower.Frontend.CodeLineTheory
open GraphKit.Orders (stepF regularF coordinateF inLevelF cutF dep_step
  dep_coord dep_cut dep_raw dep_in dep_triple dep_con dep_fire relationF dep_relation
  edgeF carrierF dep_edge dep_set)
open Prepared.Bearing.HeadSite
variable {n m d e : Nat} {Γ : List (HF.Formula n)} {Δ : List (HF.Formula m)}
  {x y z u v w g s t r a b c i j : Fin n} {f : Fin n → Fin m}
variable {α : Fin 19 → Fin n} {Ω : List (HF.Formula 1)} {R S : Fin n}
open private shortCut from Q5Bounds.Q5.Lower.Frontend.ForcingJointUnion

open private mapReverse from Q5Bounds.Q5.Lower.Frontend.ForcingJointThrough
attribute [local irreducible] stepF relationF cutF regularF history

private theorem atLow (i : Force.extend α (head Ω) Γ)
    (reg : Pf Γ (regularF (α 9)) 24) (big : Pf Γ (regularF (α 11)) 24)
    (lt : Pf Γ (.mem (α 9) (α 11)) 0)
    (hist : Pf Γ (history g (α 11)) 0)
    (hi : Pf Γ (stepF g (α 11) x x) 0)
    (early : Pf Γ (stepF g (α 9) y y) 0)
    (cut : Hit Γ (cutF x (α 9) c) 24)
    (p : Pf Γ (relationF (α 11) x y) 0) :
    Pf Γ (relationF (α 9) c y) (2^225+58) := by
  let A := stepF g (α 11) x y
  let B := stepF g (α 9) c c
  let Ξ := B :: A :: Γ
  have j : Force.extend id Γ Ξ := comp (push Γ A) (push _ B)
  have k := (atSetup Ω).ground.map i
  have low := PinBuild.stepCut k (pad reg (by decide)) (pad big (by decide)) lt hi cut
  have top := atHistory i big (pad hist (by decide)) p
  have l := PinBuild.historyCut (pad big (by decide)) lt (pad hist (by decide))
  have r : Pf Ξ (stepF g (α 9) c y) (H+124) :=
    stepDown (x:=x) (y:=y) (a:=α 9) (b:=α 11) (c:=c) (g:=g) (k.map j) (mapReverse (a:=9) (reverseAtHead Ω) (comp i j))
      (extra B (extra A reg)) (extra B (extra A big)) (carry j lt)
      (extra B (extra A hi)) (get List.mem_cons_self) (extra B (extra A early))
      (cut.shiftCut j) (get (.tail _ List.mem_cons_self))
  have q := asRelation (extra B (extra A l)) (pad r (by decide))
  have z := shortCut (extra A low) (pad q (show 2^200+36 ≤ 2^225+52 by decide))
    (small (dep_step ..)) (small (dep_relation ..)) (by decide)
  exact shortCut top z (small (dep_step ..)) (small (dep_relation ..)) (by decide)

private theorem atHigh (i : Force.extend α (head Ω) Γ)
    (reg : Pf Γ (regularF (α 9)) 24) (big : Pf Γ (regularF (α 11)) 24)
    (lt : Pf Γ (.mem (α 9) (α 11)) 0)
    (hist : Pf Γ (history g (α 11)) 0)
    (hi : Pf Γ (stepF g (α 11) x x) 0)
    (early : Pf Γ (stepF g (α 9) y y) 0)
    (cut : Hit Γ (cutF x (α 9) c) 24)
    (p : Pf Γ (relationF (α 9) c y) 0) :
    Pf Γ (relationF (α 11) x y) (2^225+55) := by
  let A := stepF g (α 9) c y
  have j : Force.extend id Γ (A :: Γ) := push Γ A
  have l := PinBuild.historyCut (pad big (by decide)) lt (pad hist (by decide))
  have u := atHistory i reg l p
  have k := (atSetup Ω).ground.map (comp i j)
  have r : Pf (A :: Γ) (stepF g (α 11) x y) (H+124) :=
    stepUp (x:=x) (y:=y) (a:=α 9) (b:=α 11) (c:=c) (g:=g) k (mapReverse (a:=9) (reverseAtHead Ω) (comp i j))
      (extra A reg) (extra A big) (extra A lt) (extra A hist) (extra A hi)
      (extra A early) (cut.shiftCut j) (get List.mem_cons_self)
  have b₀ := asRelation (pad (extra A hist) (by decide)) (pad r (by decide))
  exact shortCut u (pad b₀ (show 2^200+36 ≤ 2^225+52 by decide))
    (small (dep_step ..)) (small (dep_relation ..)) le_rfl

def comparison (a b x c y : Fin n) :=
  andF (relationF b y y)
    ((cutF x a c).imp (iffF (relationF b x y) (relationF a c y)))

theorem comparisonDepth (a b x c y : Fin n) : depth (comparison a b x c y) ≤ 430 := by
  have e := dep_relation b y y
  have u := dep_relation b x y
  have l := dep_relation a c y
  have v := dep_cut x a c
  simp only [comparison,iffF,depth_and,depth]
  omega

theorem onHistory (i : Force.extend α (head Ω) Γ)
    (reg : Pf Γ (regularF (α 9)) 24) (big : Pf Γ (regularF (α 11)) 24)
    (lt : Pf Γ (.mem (α 9) (α 11)) 0)
    (hist : Pf Γ (history g (α 11)) 0)
    (hi : Pf Γ (stepF g (α 11) x x) 0)
    (early : Pf Γ (stepF g (α 9) y y) 0) (c : Fin n) :
    Pf Γ (comparison (α 9) (α 11) x c y) (2^225+110) := by
  let A := cutF x (α 9) c
  let B := relationF (α 11) x y
  let C := relationF (α 9) c y
  have k := (atSetup Ω).ground.map i
  have lim := crossBounds (a:=α 9) (b:=α 11) (x:=x) (y:=y) (c:=y) (g:=g) k (mapReverse (a:=9) (reverseAtHead Ω) i) reg hi early
  have diag := asRelation (pad hist (by decide))
    (lim.liftStep early (highLevel k big lt hi early))
  have jc : Force.extend α (head Ω) (A :: Γ) := fun _ h => .tail _ (i _ h)
  have cut : Hit (A :: Γ) (cutF x (α 9) c) 24 :=
    ⟨get List.mem_cons_self,small (dep_cut ..)⟩
  have l := atLow (x:=x) (y:=y) (c:=c) (g:=g) (comp jc (push _ B)) (extra B (extra A reg)) (extra B (extra A big))
    (extra B (extra A lt)) (extra B (extra A hist)) (extra B (extra A hi))
    (extra B (extra A early)) (cut.under B) (get List.mem_cons_self)
  have r := atHigh (x:=x) (y:=y) (c:=c) (g:=g) (comp jc (push _ C)) (extra C (extra A reg)) (extra C (extra A big))
    (extra C (extra A lt)) (extra C (extra A hist)) (extra C (extra A hi))
    (extra C (extra A early)) (cut.under C) (get List.mem_cons_self)
  apply pad (d:=max (2^200+36) (max (2^225+58+2) (2^225+55+2)+24+2)+24) _ (by decide)
  exact (done diag).leftRight (((done l).imp.leftRight (done r).imp).imp)
    (comparisonDepth ..)

end Q5Bounds.Frontend.SetProof.Order.Compose.Joint.Ordinals
end
