import Q5Bounds.Q5.Lower.Frontend.CodeSiteRankChoiceRow

/-! # Live selector entries

Read the two explicit membership tests inside the selector row. The
small head's carrier embeds into the working carrier, and every output
in the scope is an admissible name. Ordered-pair injectivity identifies
these data with the entry the caller is inspecting. -/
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

open Foundation (carryMem)
open Atoms.EqLogic (carryActive)
open Force (carryTr)

namespace Transversal
variable {A B C X Y Z : Fin n}

open Source.Forcing.Realize.Selector (selectorF selectorDepth hitF possibleF)
open Q5Bounds.Choice.SetForcing (atomic)
open Q5Bounds.Choice.SetForcing.Atomic (five)
open private Union.single from Q5Bounds.Q5.Lower.Frontend.CodeSiteRankUnionFilterRead
variable {σ : Fin 5 → Fin n} {J R H S : Fin n} {Q : HF.Formula n}

structure Support (Γ : List (HF.Formula n)) (w : Site n) (σ : Fin 5 → Fin n) : Prop where
  cond : ∀ {m} {Δ : List (HF.Formula m)} {f : Fin n → Fin m}, Force.extend f Γ Δ →
    ∀ t, Pf Δ (.mem t (f (σ 3))) 72 → Pf Δ (Force.valid (w.map f) t) (2^136)
  label : ∀ {m} {Δ : List (HF.Formula m)} {f : Fin n → Fin m}, Force.extend f Γ Δ →
    ∀ x, Pf Δ (.mem x (f (σ 1))) 96 → Pf Δ (named (w.map f) x) (2^136)

theorem Support.map (s : Support Γ w σ) (i : Force.extend f Γ Δ) :
    Support Δ (w.map f) (f ∘ σ) :=
  ⟨fun j => s.cond (comp i j),fun j => s.label (comp i j)⟩

private theorem clean (E : Order.EqEnv Γ) (k : Pf Γ (VonNeumannArithmetic.ordered x c r) 24)
    (o : Pf Γ (VonNeumannArithmetic.ordered y z r) 24)
    (g : Pf Γ (doubleton t t c) 48) (v : Pf Γ (Force.valid w t) (2^136))
    (b : Pf Γ (named w x) (2^136)) :
    Pf Γ (Family.entryClauses w.carrier w.names y z) (2^138) := by
  let D := doubleton t t c
  let L := Force.valid w t
  let N := named w x
  let Δ := D :: L :: N :: Γ
  have i : Force.extend id Γ Δ := Atoms.EqLogic.keep fun _ j => .tail _ (.tail _ (.tail _ j))
  have u := Union.Read.clean (w:=w) (s:=t) (E.map i) (carry i k) (carry i o)
    (get List.mem_cons_self) (get (.tail _ List.mem_cons_self))
    (get (.tail _ (.tail _ List.mem_cons_self)))
  refine pad (u.supplyAll le_rfl (e:=2^136) ?_) (by decide)
  intro p hp
  rcases List.mem_cons.mp hp with rfl|hp
  · exact pad g (by decide)
  rcases List.mem_cons.mp hp with rfl|hp
  · exact v
  rcases List.mem_cons.mp hp with rfl|hp
  · exact b
  exact get hp

theorem Support.legal (s : Support Γ w σ) (E : Order.EqEnv Γ)
    (a : BoundedName.Table Γ selection σ J C) :
    Live.Rows Γ w C := by
  apply a.live
  intro m Δ f i x c r obs h
  refine pad (openRow (d:=2^138) h (of_decide_eq_true rfl) ?_) (by decide)
  intro l Ξ g j z y t k tag p
  obtain ⟨u,b⟩ := rowFacts p
  have e := comp i j
  exact clean (w:=w.map (g ∘ f)) (y:=g x) (z:=g c)
    (E.map e) k (carry j obs) tag (s.cond e t u) (s.label e y b)

/-- Move a test to the output of the observed pair. -/
private theorem replace (E : Order.EqEnv Γ) (a : Pf Γ (.eq x y) 600)
    (h : Hit Γ (row σ x t) 48) : Hit Γ (row σ y t) 8192 := by
  have b := h.size
  unfold row at b
  rw [depth_rename] at b
  have law := E.substitute criteria (b.trans (by decide))
    (d:=600) (Fin.cases t (Fin.cases x σ)) (Fin.cases t (Fin.cases y σ))
    (Fin.cases (pad (E.refl t) (by decide))
      (Fin.cases a fun i => pad (E.refl (σ i)) (by decide)))
  exact ⟨pad (ap law h.pf) (by omega), by rw [row,depth_rename]; exact b⟩

private theorem below (E : Order.EqEnv Γ) (o : Pf Γ (Filter.mark w p z) 24)
    (h : Pf Γ (doubleton t t c) 48) (a : Pf Γ (.eq c z) 600) :
    Pf Γ (edge w p t) 4144 := by
  let P := doubleton t t c
  have l := Union.Read.below (w:=w) (s:=t) (y:=c) (E.push P)
    (Order.extra P o) (get List.mem_cons_self) (Order.extra P a)
  exact l.inlineProof h

/-- Recover the actual assigning head, its original ground test, and
the edge of the current working condition to that head. -/
theorem read (E : Order.EqEnv Γ)
    (a : BoundedName.Table Γ selection σ J C)
    (obs : Pf Γ (Atoms.EqLogic.active w p x C) 512)
    (sm : depth Q ≤ 430)
    (go : ∀ {m} {Δ : List (HF.Formula m)} {f : Fin n → Fin m}, Force.extend f Γ Δ →
      ∀ t, Pf Δ (edge (w.map f) (f p) t) 4144 →
      Hit Δ (row (f ∘ σ) (f x) t) 8192 → Pf Δ (rename f Q) d) :
    Pf Γ Q (d+1000) := by
  refine pad (a.readActive (d:=d+240) obs sm ?_) (by omega)
  intro m Δ f i c r k ac _ h
  refine openRow h ((depth_rename ..).le.trans sm) ?_
  intro l Ξ g j z y t o tag b
  have e := comp i j
  have pairs := Union.Read.matchRow (E.map e) o
    (show Pf Ξ (VonNeumannArithmetic.ordered (g (f x)) (g c) (g r)) 24 from carry j k)
  rw [Line.rename_comp]
  exact go e t (below (w:=(w.map f).map g) (p:=g (f p)) (E.map e)
    (carry j ac) tag pairs.2) (replace (E.map e) pairs.1 b)

end Transversal

end Q5Bounds.Frontend.SetProof.Search.Reflection.Operation.Forward.Joint.Lookup.Listing
end
