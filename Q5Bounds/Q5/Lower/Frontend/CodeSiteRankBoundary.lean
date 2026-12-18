import Q5Bounds.Q5.Lower.Frontend.CodeSiteRank
import Q5Bounds.Q5.Lower.Frontend.CodeDiagonalNameLevel
import Q5Bounds.Q5.Lower.Frontend.ForcingMeasureCardEdge

/-! # Crossing the boundary of the listed universe

An actual active child of the listing lies in the ground level.
A name in that level yields an empty tag, and hence is forced into
the listing by any valid condition. The two facts apply at different
conditions and to names obtained in arbitrarily extended contexts.
-/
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

open Atoms.EqLogic (activeDepth memAt)
open Greatest.Permutation.Diagonal (components down)
open Order.Compose (sub small ordOfReg)
open Measure.Pinned (targetSite)
open private Family.tagSubset from Q5Bounds.Q5.Lower.Frontend.CodeFamilyLiveBound
open private Graph.activate from Q5Bounds.Q5.Lower.Frontend.CodeCheckRealise
variable {α : Fin 19 → Fin n}

structure Inside (Γ : List (HF.Formula n)) (w : Site n) (L y : Fin n) (d : Nat) : Prop where
  low : Pf Γ (.mem y L) d
  live : Pf Γ (named w y) d

theorem Inside.map (a : Inside Γ w L y d) (e : Force.extend f Γ Δ) :
    Inside Δ (w.map f) (f L) (f y) d :=
  ⟨carry e a.low,carry e a.live⟩

private theorem included (a : CheckRank.Frame Γ κ L) (l : Pf Γ (.mem x L) d) :
    Pf Γ (sub x L) (max (max d 0) (2^100)+1606) := by
  have i := Order.added (.mem 0 x.succ) Γ
  have r := down (a.map i) (x:=x.succ) (y:=0) (carry i l) (get (d:=0) List.mem_cons_self)
  exact (done r).imp.all (of_decide_eq_true rfl)

private theorem opening {P : HF.Formula (n+1)} (_ : Hit Γ (ex P) d) :
    Force.extend Fin.succ Γ (P :: Γ.map (rename Fin.succ)) := Order.added P Γ

private theorem entryBound (a : CheckRank.Frame Γ κ L) (s : Pf Γ (sub x L) d)
    (h : Pf Γ (entry x y c) 24) : Pf Γ (.mem y L) (max d (2^100)+3600) := by
  have t := Hit.mk h (small (Graph.entDepth ..))
  have e := opening t
  have z : Hit _ (sub x.succ L.succ) d := ⟨carry e s,of_decide_eq_true rfl⟩
  have low : Pf _ (.mem 0 L.succ) (max (d+2) 24+1) :=
    ap (z.atSlot 0).pf t.opened.right.pf
  have b := (components (a.map e) low t.opened.left.pf).1
  exact pad (t.elim (p:=.mem y L) (done b) (of_decide_eq_true rfl)) (by omega)

private theorem live (a : FamilySite.Data Γ w W κ L b M)
    (i : Pf Γ (named w x) d) (j : Pf Γ (Atoms.EqLogic.active w p y x) 512) :
    Pf Γ (named w y) (d+(2^100+4200)) := by
  have k := Force.addContext Γ (named w x)
  have t := a.map k
  have e := NameChild.ofActive (w:=w) (x:=x) (p:=p) (y:=y)
    t.high.ground (ordOfReg t.high.reg) t.names (get List.mem_cons_self)
    (Order.extra _ j)
  exact e.inlineProof i

private theorem fromActive (a : FamilySite.Data Γ w W κ L b M)
    (i : Pf Γ (named w x) d) (s : Pf Γ (sub x L) h) (j : Pf Γ (Atoms.EqLogic.active w p y x) 512) :
    Inside Γ w L y (max d h + 2^120) := by
  refine ⟨?_,pad (live a i j) (by omega)⟩
  have t := Hit.mk j (small (activeDepth ..))
  have e := opening t
  have b := entryBound (a.low.map e) (x:=x.succ) (y:=y.succ) (c:=0)
    (carry e s) t.opened.left.pf
  exact pad (t.elim (p:=.mem y L) (done b) (of_decide_eq_true rfl)) (by omega)

theorem Universe.read (u : Universe Γ α U W M)
    (j : Pf Γ (Atoms.EqLogic.active (targetSite α) p y U) 512) :
    Inside Γ (targetSite α) (α 12) y (57 + 2^120) :=
  fromActive u.data u.name (Family.tagSubset u.law) j

theorem Inside.child (a : Inside Γ w L x d) (data : FamilySite.Data Γ w W κ L b M)
    (j : Pf Γ (Atoms.EqLogic.active w p y x) 512) :
    Inside Γ w L y (d + 2^121) := by
  have t := fromActive data a.live (included data.low a.low) j
  exact ⟨pad t.low (by omega),pad t.live (by omega)⟩

theorem Inside.activate (a : Inside Γ w L y d) (data : FamilySite.Data Γ w W κ L b M)
    (law : Pf Γ (Law w L U) 0) (pair : Order.pairLaw n ∈ Γ)
    (zero : Pf Γ (ex (empty 0)) 512) (p : Fin n) :
    Pf Γ (Atoms.EqLogic.active w p y U) (2*d + 2^245) := by
  let C := Graph.contributes y U
  have j := Force.addContext Γ (HF.Formula.mem y L)
  have k := Force.addContext (.mem y L :: Γ) (named w y)
  have tag : Pf Γ C (d + (d + (2^120 + 223))) := by
    have v := contributes (w:=w) (y:=y) (U:=U) (L:=L) (data.map (comp j k))
      (Order.extra _ (Order.extra _ law))
      (get (.tail _ List.mem_cons_self)) (get List.mem_cons_self)
    exact (v.inlineProof (Order.extra _ a.live)).inlineProof a.low
  have z := Force.addContext Γ C
  have eq := data.low.ground.equality.map z
  have activeRow := Graph.activate (u:=y) (y:=y) (z:=U) w p eq (.tail _ pair)
    (Order.extra _ zero) (pad (eq.refl y) (by decide)) (get List.mem_cons_self)
  exact pad (activeRow.inlineProof tag) (by omega)

open Prepared.Bearing.HeadSite (expanded)
open Order.Compose.Joint.Ordinals (headClosed)

theorem Universe.force (u : Universe Γ α U W M)
    (e : Force.extend α (expanded (target (site Ω))) Γ)
    (s : Inside Γ (targetSite α) (α 12) y d)
    (v : Pf Γ (Force.valid (targetSite α) p) 512) :
    Pf Γ (memAt (targetSite α) p y U) (2*d + 2^246) := by
  let Ξ := full (Joint.augment (baseList (site Ω)))
  let Λ := withCollection (Operation.base Ξ)
  have c := (headClosed (setupTheory Λ)).map e
  have pair : Order.pairLaw n ∈ Γ := c _ (inputPairing _)
  have seed : closedAtInput NumberSetup.seed ∈ setupTheory Λ :=
    inductionKept (.tail _ (numberSeed _))
  have zero : Pf Γ (ex (empty 0)) 512 := NumberCases.obtainZero (get (c _ seed))
  have A := Measure.Pinned.siteAt e (setupSite (collectionInputs (Operation.base Ξ)))
  exact pad (childMember A v (s.activate u.data u.law pair zero p)) (by unfold T; omega)

end Q5Bounds.Frontend.SetProof.Search.Reflection.Operation.Forward.Joint.Lookup.Listing
end
