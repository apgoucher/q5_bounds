import Q5Bounds.Q5.Lower.Frontend.CodeSiteRankPairRows
import Q5Bounds.Q5.Lower.Frontend.CodeDecideForward
import Q5Bounds.Q5.Lower.Frontend.CodeDecideGround

/-! # From the two active rows to the forced disjunction -/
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

namespace PairRows

private theorem reversed (A : Foundation.Data Γ w) (v : Pf Γ (Force.valid w s) 512)
    (e : Pf Γ (eqAt w s x a) (J+64)) : Pf Γ (eqAt w s a x) (2^246) := by
  have i := Force.addContext Γ (eqAt w s x a)
  have g := (A.map i).symmetry (x:=x) (y:=a) (carryValid i v) (get List.mem_cons_self)
  exact pad (g.inlineProof e) (by decide)

private theorem exclude (A : Foundation.Data Γ w) (E : Order.EqEnv Γ)
    (vs : Pf Γ (Force.valid w s) 512) (sp : Pf Γ (edge w s p) (2^245))
    (uc : Pf Γ (eqAt w s u c) 512) (xa : Pf Γ (eqAt w s x a) (J+64))
    (no : Pf Γ (notEq w p u x) 512) (ca : Pf Γ (.eq c a) 0) :
    Pf Γ .bot (2^246+32) := by
  have e := toForced E A vs (pad ca (by decide))
  have h := ap (ap (ap (A.here.trans s u c a) vs) uc) e
  have k := ap (ap (ap (A.here.trans s u a x) vs) h) (reversed A vs xa)
  exact pad (denyEq vs sp no k) (by decide)

private theorem contradictionAt (A : Foundation.Data Γ w) (E : Order.EqEnv Γ)
    (rows : PairRows Γ a b z) (vs : Pf Γ (Force.valid w s) 512)
    (sq : Pf Γ (edge w s r) (2^245)) (sp : Pf Γ (edge w s p) 512)
    (act : Pf Γ (Atoms.EqLogic.active w s c z) 512) (uc : Pf Γ (eqAt w s u c) 512)
    (xa : Pf Γ (eqAt w s x a) (J+64)) (yb : Pf Γ (eqAt w s y b) (J+64))
    (nx : Pf Γ (notEq w r u x) 512) (ny : Pf Γ (notEq w p u y) 512) :
    Pf Γ .bot (2^246+52) := by
  have split := Hit.mk (rows.either E act) (of_decide_eq_true rfl)
  refine Graph.casesOr (R:=.bot) (e:=2^246+32) (j:=2^246+32) split (of_decide_eq_true rfl) ?_ ?_
  · have i := Force.addContext Γ (.eq c a)
    exact exclude (A.map i) (E.push _) (carryValid i vs) (carryEdge i sq)
      (carryEq i uc) (carryEq i xa) (carryNotEq i nx) (get List.mem_cons_self)
  · have i := Force.addContext Γ (.eq c b)
    exact exclude (A.map i) (E.push _) (carryValid i vs) (pad (carryEdge i sp) (by decide))
      (carryEq i uc) (carryEq i yb) (carryNotEq i ny) (get List.mem_cons_self)

theorem forward (A : Foundation.Data Γ w) (E : Order.EqEnv Γ)
    (rows : PairRows Γ a b z) (vt : Pf Γ (Force.valid w t) 512)
    (xa : Pf Γ (eqAt w t x a) (2^245)) (yb : Pf Γ (eqAt w t y b) (2^245))
    (m : Pf Γ (memAt w t u z) 512) :
    Pf Γ (tr w t (three u x y) (orF (.eq 0 1) (.eq 0 2))) (2^247) := by
  refine pad (belowI (σ:=three u x y) (a:=N (.eq 0 1)) (b:=.eq 0 2)
    (d:=2^246+1900) (by decide) ?_) (by decide)
  intro l Λ g j q vq qt no
  rw [SetArithmetic.three_map] at no ⊢
  have n : Pf Λ (notEq (w.map g) q (g u) (g x)) 512 := no
  change Pf Λ (tr (w.map g) q (two (g u) (g y)) (.eq 0 1)) _
  refine pad (regular (σ:=two (g u) (g y)) (d:=2^246+1800)
    (A.map j) vq (.eq 0 1) (by decide) ?_) (by decide)
  intro r Θ h k p vp pq ne
  rw [SetArithmetic.two_map] at ne
  have D := (A.map j).map k
  have vv := carryValid k vq
  have tt := carryValid (comp j k) vt
  have pt := Foundation.chain D (pad tt (by decide)) (pad vv (by decide))
    (pad vp (by decide)) pq (carryEdge k qt)
  have m' := Foundation.carryMem (comp j k) m
  refine pad (Foundation.witness (k:=2^246+52) m' (pad vp (by decide)) pt ?_) (by decide)
  intro w' Ξ f i s c vs sp act uc
  have d := D.map i
  have sq := Foundation.chain d (pad (carryValid i vv) (by decide))
    (pad (carryValid i vp) (by decide)) (pad vs (by decide)) sp (carryEdge i pq)
  have st := Foundation.chain d (pad (carryValid i tt) (by decide))
    (pad (carryValid i vp) (by decide)) (pad vs (by decide)) sp (carryEdge i pt)
  have l := comp (comp j k) i
  have ca := carryEq l xa
  have cb := carryEq l yb
  have sa := d.lowerEq (carryValid i tt) vs st ca
  have sb := d.lowerEq (carryValid i tt) vs st cb
  have ny : Pf Θ (notEq ((w.map g).map h) p (h (g u)) (h (g y))) 512 := ne
  have nx := carryNotEq (comp k i) n
  exact contradictionAt d (E.map l) (rows.map l) vs (pad sq (by decide)) sp act uc
    (pad sa (by decide)) (pad sb (by decide)) nx (carryNotEq i ny)

end PairRows

end Q5Bounds.Frontend.SetProof.Search.Reflection.Operation.Forward.Joint.Lookup.Listing
end
