import Q5Bounds.Q5.Lower.Frontend.CodeSiteRankUnionReverseEntry

/-! # The guarded existential forces membership in the union

Regularity reduces this to an arbitrary condition denying membership.
Supply the existential with a refuter which opens the two membership
assumptions at successive conditions. The first assumption must descend
to the condition at which the second is supplied. The proof of the
guard is unused in this direction. -/
noncomputable section
namespace Q5Bounds.Frontend.SetProof.Search.Reflection.Operation.Forward.Joint.Lookup.Listing
open Q5Bounds.Q5.Lower
open LaverWA0 VonNeumannArithmetic
open CodeInduction
open SetArithmetic (rename two)
open GraphKit (depth depth_and depth_ex depth_rename)
open Order.Compose (Hit Goal done level)
open Force (Pf K T Site named get ap pad carry comp)
open Decide
open Decide.CheckSeparation (describe takeTest useFilter carryDescription)
open private Line.rename_and Line.rename_ex Line.rename_comp
  from Q5Bounds.Q5.Lower.Frontend.CodeLineTheory
variable {n m d h : Nat} {Γ : List (HF.Formula n)} {Δ : List (HF.Formula m)}
  {w : Site n} {f : Fin n → Fin m} {Ω : List (HF.Formula 1)}
  {W κ L b M U x y c p : Fin n} {q : HF.Formula n}

open Prepared.Tag
open Prepared.Bearing.HeadSite (expanded)
open Measure.Pinned (targetSite)
open Force (Bundle tr)
open private Line.downF Line.powersF Line.commonF Line.omegaF
  from Q5Bounds.Q5.Lower.Frontend.CodeRegion

open Force (valid edge carryValid carryEdge N)
open Atoms.EqLogic (eqAt memAt carryEq)
open SetArithmetic (three)
variable {s r t z u v a b j : Fin n} {α : Fin 19 → Fin n}

namespace Union
open Atoms.EqLogic (active)

open Foundation (carryMem)
open Atoms.EqLogic (carryActive)
open private lower from Q5Bounds.Q5.Lower.Frontend.CodeSiteRankDown
variable {o : Fin n}

private def testUnion : HF.Formula 4 := andF (.mem 0 2) (.mem 1 0)
private def reject : HF.Formula 3 := .all (.imp (.mem 0 3) (N testUnion))

private theorem Denial.curry (σ : Fin 4 → Fin n)
    (h : Denial Γ w r t (σ 1) (σ 2) u z d) :
    Pf Γ (tr w t σ (.imp (.mem 0 2) (N (.mem 1 0)))) (max d Decide.H + 1600) := by
  refine pad (belowI (d:=max d Decide.H + 1590) (of_decide_eq_true rfl) ?_) (by omega)
  intro m Δ f i q vq qt vx
  have hq := h.next i q vq qt
  refine belowI (a:=.mem 1 0) (b:=.bot) (d:=max d Decide.H + 1580) (by decide) ?_
  intro l Ξ g j s vs sq av
  have hs := hq.next j s vs sq
  have a : Pf Δ (memAt (w.map f) q (f (σ 0)) (f (σ 2))) 512 := vx
  have y := lower hs.data (carryValid j vq) vs sq (carryMem j a)
  exact pad (hs.contradiction (v:=g (f (σ 0))) (pad y (by decide)) av)
    (by unfold Decide.H T;omega)

private theorem Denial.refute (σ : Fin 4 → Fin n)
    (h : Denial Γ w r t (σ 1) (σ 2) u z d)
    (src : Pf Γ (tr w t σ testUnion) 512) :
    Pf Γ .bot (max d Decide.H + 1610) := by
  have l := Force.self h.data.order (pad h.vt (by decide))
  exact pad (Force.mp (σ:=σ) (a:=.imp (.mem 0 2) (N (.mem 1 0))) (b:=.bot)
    (e:=max d Decide.H + 1600) (of_decide_eq_true rfl) src (pad h.vt (by unfold Decide.H;omega))
    (pad l (by unfold Decide.H T;omega)) (h.curry σ)) (by omega)

private theorem Denial.refuter (σ : Fin 3 → Fin n)
    (h : Denial Γ w r t (σ 0) (σ 1) u z d) :
    Pf Γ (tr w t σ reject) (max d Decide.H + 1700) := by
  refine pad (forallI (d:=max d Decide.H + 1694) (of_decide_eq_true rfl) ?_) (by omega)
  intro m Δ f i v _
  refine belowI (d:=max d Decide.H + 1684) (by decide) ?_
  intro k Ξ g j s vs st _
  have hs := h.next (comp i j) s vs st
  refine belowI (a:=testUnion) (b:=.bot) (d:=max d Decide.H + 1674) (by decide) ?_
  intro l Θ k' j' q vq qs src
  let ρ : Fin 4 → Fin l := k' ∘ g ∘ Fin.cases v (f ∘ σ)
  have a : Denial Θ (((w.map f).map g).map k') (k' (g (f r))) q (ρ 1) (ρ 2)
      (k' (g (f u))) (k' (g (f z))) (max T (max T d+5)+5) := hs.next j' q vq qs
  exact pad (a.refute ρ src) (by unfold Decide.H T;omega)

theorem backward (A : Foundation.Data Γ w) (ord : Force.Preorder Γ w) (rows : Compress Γ w u z)
    (vt : Pf Γ (Force.valid w t) 512) (xu : Pf Γ (eqAt w t x u) (2^245))
    (h : Pf Γ (tr w t (three a x U) query) 512) :
    Pf Γ (memAt w t a z) (2^248) := by
  refine pad (Decide.regular (σ:=two a z) (d:=2^247) A vt (.mem 0 1) (by decide) ?_) (by decide)
  intro m Δ f i r vr rt no
  rw [SetArithmetic.two_map] at no
  have D := A.map i
  have l := Force.self D.order (pad vr (by decide))
  have v := D.lowerEq (carryValid i vt) vr rt (carryEq i xu)
  have q : Denial Δ (w.map f) r r (f a) (f x) (f u) (f z) (2^245+4) :=
    ⟨D,ord.map i,Compress.map rows i,vr,vr,pad l (by decide),no,pad v (by decide)⟩
  have j := Force.carryTr i h
  rw [SetArithmetic.three_map] at j
  have c := q.refuter (three (f a) (f x) (f U))
  exact pad (Force.mp (σ:=three (f a) (f x) (f U)) (a:=reject) (b:=.bot)
    (e:=max (2^245+4) Decide.H+1700) (of_decide_eq_true rfl) j
    (pad vr (by decide)) (pad rt (by decide)) c) (by decide)

end Union

end Q5Bounds.Frontend.SetProof.Search.Reflection.Operation.Forward.Joint.Lookup.Listing
end
