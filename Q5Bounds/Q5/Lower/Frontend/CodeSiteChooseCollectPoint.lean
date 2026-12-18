import Q5Bounds.Q5.Lower.Frontend.CodeSiteChooseSupportBase
import Q5Bounds.Q5.Lower.Frontend.CodeCollectBoundsBase

/-! # The predicate used when collecting common support bounds

For each selector, quantify over all its images. Functionality means
one actual image and a bound for it prove this predicate. Conversely a
collected witness gives a bound for the requested image directly.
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
variable {M V H B D η e w τ i p y a δ T g t ρ U C : Fin n} {Q : HF.Formula n}

open GraphKit.Orders (coordinateF dep_coord dep_in)
open GraphKit.Orders (regularF)
variable {s r : Fin n}
variable {θ α β j x' a' b' : Fin n}
open Greatest.Permutation (openRow)

namespace Collect
open CollectBounds (atPair below)
variable {index : Bool}

def point (index : Bool) (e θ p i : Fin n) :=
  HF.Formula.all ((entry e.succ p.succ 0).imp (supportAt index 0 θ.succ i.succ))

def predicate (index : Bool) : HF.Formula (2+2) := point index 2 3 0 1

theorem renPoint (f : Fin n → Fin m) :
    rename f (point index e θ p i) = point index (f e) (f θ) (f p) (f i) := by
  simp only [point,rename,Order.renameEntry,renSupported]
  rfl

theorem atPoint (index : Bool) (e θ p i : Fin n) :
    atPair (predicate index) (two e θ) p i = point index e θ p i := by
  rw [atPair,predicate,renPoint]
  rfl

theorem pointSize (index : Bool) (e θ p i : Fin n) :
    depth (point index e θ p i) ≤ 300 := by
  have z := supportSize index (0 : Fin (n+1)) θ.succ i.succ
  simp only [point,depth,AddSeed.entryDepth]
  omega

theorem size (index : Bool) : depth (predicate index) ≤ 300 := pointSize ..

private theorem atKey (fn : Pf Γ (functional e) 168)
    (l : Pf Γ (entry e p y) 144) (r : Pf Γ (entry e p x) 0) :
    Pf Γ (.eq y x) 176 := by
  have t : Hit Γ (functional e) 168 := ⟨fn,by rw [AddSeed.functionalDepth]; decide⟩
  have a : Hit Γ ((entry e p y).imp ((entry e p x).imp (.eq y x))) 174 :=
    ((t.atSlot p).atSlot y).atSlot x
  exact ((a.ap l).ap r).pf

theorem produce (E : EqEnv Γ) (fn : Pf Γ (functional e) 168)
    (link : Pf Γ (entry e p y) 144) (low : Hit Γ (supportAt index y θ i) 24) :
    Pf Γ (atPair (predicate index) (two e θ) p i) 2000 := by
  let P := entry e.succ p.succ 0
  let g := added P Γ
  have u := E.map g
  have a := atKey (e:=e.succ) (p:=p.succ) (y:=y.succ) (x:=0)
    (carry g fn) (carry g link) (get List.mem_cons_self)
  have eq : ∀ j, Pf (P :: Γ.map (rename Fin.succ))
      (.eq (three y.succ θ.succ i.succ j) (three 0 θ.succ i.succ j)) 176 :=
    Fin.cases a (Fin.cases (pad (u.refl _) (by decide))
      (Fin.cases (pad (u.refl _) (by decide)) fun j => j.elim0))
  have z := supportSize index (0 : Fin 3) 1 2
  have r := u.substitute _ (z.trans (by decide))
    (three y.succ θ.succ i.succ) (three 0 θ.succ i.succ) eq
  have v := low.map g
  rw [renSupported,renSupported] at r
  rw [renSupported] at v
  have h : Pf (P :: Γ.map (rename Fin.succ)) (supportAt index 0 θ.succ i.succ) 1994 :=
    pad (ap r v.pf) (by omega)
  rw [atPoint]
  exact (done h).imp.all (Order.Compose.small (pointSize ..))

private theorem liftRank (a : Rank.Layer Γ β) (lt : Pf Γ (.mem i β) 24)
    (h : Hit Γ (rank y θ i) 146) : Pf Γ (rank y θ β) (2^101) := by
  let P := HF.Formula.mem 0 y.succ
  let Q := inLevelF 0 θ.succ
  let u := Force.comp (added P Γ) (Joint.push _ Q)
  have l := a.map u
  have k := h.fresh.start.start
  have z := Order.Compose.mono l.ground l.ordinal l.existsLevel (carry u lt) k.pf
  exact pad ((done z).imp.imp.all (Order.Compose.small (supportSize false y θ β))) (by decide)

private theorem liftIndex (a : Rank.Layer Γ β) (lt : Pf Γ (.mem i β) 24)
    (h : Hit Γ (idx y θ i) 146) : Pf Γ (idx y θ β) (2^101) := by
  let P := hasF y.succ.succ.succ θ.succ.succ.succ 2 1 0
  let Γ₁ := Γ.map (rename Fin.succ)
  let Γ₂ := Γ₁.map (rename Fin.succ)
  let u := Force.comp (Force.comp (Order.Compose.up Γ) (Order.Compose.up Γ₁)) (added P Γ₂)
  have z := Order.Compose.trans (a.map u).ordinal (carry u lt) h.fresh.fresh.fresh.start.pf
  exact pad ((done z).imp.all.all.all (Order.Compose.small (supportSize true y θ β))) (by decide)

theorem usePoint (a : Rank.Layer Γ β) (lt : Pf Γ (.mem i β) 24)
    (link : Pf Γ (entry e p y) 144) (h : Pf Γ (atPair (predicate index) (two e θ) p i) 24) :
    Pf Γ (supportAt index y θ β) (2^101) := by
  rw [atPoint] at h
  have v := (Hit.mk h (Order.Compose.small (pointSize ..))).atSlot y
  simp only [rename,Order.renameEntry,renSupported] at v
  have z : Hit Γ (supportAt index y θ i) 146 := (v.ap link).pad (by decide)
  cases index
  · exact liftRank a lt z
  · exact liftIndex a lt z

end Collect

end Q5Bounds.Frontend.SetProof.Prepared.Bearing.HeadSite.Five.Mixing
end
