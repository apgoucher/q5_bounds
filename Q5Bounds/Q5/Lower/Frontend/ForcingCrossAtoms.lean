import Q5Bounds.Q5.Lower.Frontend.ForcingCrossInduction

/-! # The literal membership and equality laws on either side of a cut -/

noncomputable section
namespace Q5Bounds.Frontend.SetProof.Order.Compose.Joint.Ordinals.Literal

open Q5Bounds.Q5.Lower
open LaverWA0 VonNeumannArithmetic
open CodeInduction CodeInduction.ForcedFinish
open GraphKit (depth depth_rename depth_and)
open GraphKit.Orders (cutF edgeF carrierF dep_edge dep_relation dep_set)
open Force (Pf K get ap pad carry comp T Site)
open SetArithmetic (rename two)
open private Line.rename_and Line.rename_comp from Q5Bounds.Q5.Lower.Frontend.CodeLineTheory
open private shortCut from Q5Bounds.Q5.Lower.Frontend.ForcingJointUnion
open Atoms.EqLogic (eqAt memAt included)
open Measure.Pinned (sourceSite targetSite)
open GraphKit.NameTests (nameSet)
open Foundation.Chain (eval box)
open Line.Ground (beforeF inductionF progressiveF)
attribute [local irreducible] Force.tr

variable {n m d e : Nat} {Γ : List (HF.Formula n)} {Δ : List (HF.Formula m)}
  {x y z u p a b c : Fin n} {f : Fin n → Fin m} {A : Site n}
  {α : Fin 19 → Fin n} {Ω : List (HF.Formula 1)} {R S : Fin n}

open Foundation.Chain (ordinaryInput evalDepth)
open Prepared Prepared.Bearing

/-- Both literal atomic comparisons at a specified cut, with the actual name slots. -/
def both (α : Fin 19 → Fin n) (R S p c x y : Fin n) :=
  andF (iffF (eqAt (targetSite α) p x y) (eqAt (sourceSite α R S) c x y))
    (iffF (memAt (targetSite α) p x y) (memAt (sourceSite α R S) c x y))

theorem bothDepth (α : Fin 19 → Fin n) (R S p c x y : Fin n) :
    depth (both α R S p c x y) ≤ 93 := by
  have u := Atoms.EqLogic.eqDepth (targetSite α) p x y
  have v := Atoms.EqLogic.eqDepth (sourceSite α R S) c x y
  have a : depth (memAt (targetSite α) p x y) ≤ 86 := Atoms.Mem.memDepth ..
  have b : depth (memAt (sourceSite α R S) c x y) ≤ 86 := Atoms.Mem.memDepth ..
  simp only [both,iffF,depth_and,depth]
  omega

private theorem compareMember (s : Scope Γ Ω α R S y) (ih : Children Γ α R S x y)
    (pt : Point Γ α p c) :
    Goal Γ (iffF (memAt (targetSite α) p x y) (memAt (sourceSite α R S) c x y)) (2*T+943) := by
  let F := memAt (targetSite α) p x y
  let E := memAt (sourceSite α R S) c x y
  have i := push Γ F
  have j := push Γ E
  have l := memberDown (s.map i) (ih.map i) (pt.map i) (get List.mem_cons_self)
  have r := memberUp (s.map j) (ih.map j) (pt.map j) (get List.mem_cons_self)
  exact (done l).imp.leftRight (done r).imp

private theorem together (s : Scope Γ Ω α R S y)
    (nx : Pf Γ (.mem x S) T) (pt : Point Γ α p c)
    (h : Pf Γ (eval P (params α R S) x) T) :
    Pf Γ (both α R S p c x y) (2*T+967) := by
  have z := specializeP (x:=x) (z:=y) s.introHead h
    (pad nx (by decide)) (pad s.ny (by decide)) pt
  have k := childrenOfP s (pad nx (by decide)) h
  have g : Goal Γ (both α R S p c x y) (2*T+967) :=
    (done z.pf).leftRight (compareMember s k pt)
  exact g (small (bothDepth ..))

theorem atomsAt (s : Scope Γ Ω α R S y) (ind : ordinaryInput P ∈ Ω)
    (nx : Pf Γ (.mem x S) T) (pt : Point Γ α p c) :
    Pf Γ (both α R S p c x y) (2*T+1161) := by
  let H := eval P (params α R S) x
  have j := push Γ H
  have z := atNameP s.tables ind x
  have h := together (x:=x) (s.map j) (extra H nx) (pt.map j) (get List.mem_cons_self)
  have q : depth H ≤ 430 := by
    unfold H
    rw [evalDepth]
    exact small smallP
  exact shortCut z (pad h (show 2*T+967 ≤ 2*T+1158 by decide)) q (small (bothDepth ..)) le_rfl

/-- The earlier carrier description comes from the head. Cut both descriptions
into the proof once around the induction and reuse the supplied early name table. -/
theorem atoms (i : Force.extend α (head Ω) Γ) (col : Atoms.Equation.Instances Ω)
    (ind : ordinaryInput P ∈ Ω) (desc : Pf Γ (Order.describes edgeF R (α 9)) (T+48))
    (names : Pf Γ (rename (two S (α 9)) nameSet) (T+48))
    (nx : Pf Γ (.mem x S) T) (ny : Pf Γ (.mem y S) T) (pt : Point Γ α p c) :
    Pf Γ (both α R S p c x y) (2*T+1167) := by
  let C := Order.describes carrierF (α 3) (α 9)
  let D := Order.describes edgeF R (α 9)
  let Ξ := D :: C :: Γ
  have j : Force.extend id Γ Ξ := comp (push Γ C) (push _ D)
  have sc : Scope Ξ Ω α R S y :=
    ⟨(fun _ m => .tail _ (.tail _ (i _ m))),col,get (.tail _ List.mem_cons_self),get List.mem_cons_self,
      extra D (extra C names),carry j ny⟩
  have h := atomsAt (x:=x) sc ind (carry j nx) (pt.map j)
  have car := carry i (HeadSite.facts (setupTheory (insert Ω))).sourceE
  rw [Line.rename_comp,SetArithmetic.two_map] at car
  have c₀ : depth C ≤ 430 := (depth_rename ..).le.trans
    (dep_set carrierF ((dep_relation 1 0 0).trans (by decide)))
  have d₀ : depth D ≤ 430 := (depth_rename ..).le.trans (dep_set _ dep_edge)
  have b := small (bothDepth α R S p c x y)
  have l := shortCut (extra C desc) h d₀ b (by decide)
  exact shortCut car l c₀ b (by decide)

end Q5Bounds.Frontend.SetProof.Order.Compose.Joint.Ordinals.Literal
end
