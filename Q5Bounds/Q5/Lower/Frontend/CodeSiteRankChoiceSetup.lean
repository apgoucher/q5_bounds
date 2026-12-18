import Q5Bounds.Q5.Lower.Frontend.CodeSiteRankChoice
import Q5Bounds.Q5.Lower.Frontend.CodeSiteRankChoiceLive
import Q5Bounds.Q5.Lower.Frontend.CodeSiteRankChoiceWrite

/-! # Building the selector name from the local order

The antecedent asks for a stage and two facts about ground rows.
Separate out the table at that stage. The selector used for the hit and
comparison clauses is this very table, read at its actual activation.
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

/-- Applying Separate can already cost 2^248. Keep room for the
subsequent projections and comparisons before paying for two lookups. -/
abbrev agreementHeight := 2^248 + 2^246

/-- The remaining conditions on a small head. They concern only the
five parameters and the ground test, before the selector is allocated. -/
structure Head (Γ : List (HF.Formula n)) (w : Site n) (L J B : Fin n)
    (σ : Fin 5 → Fin n) : Prop extends Support Γ w σ where
  dense : ∀ {m} {Δ : List (HF.Formula m)} {f : Fin n → Fin m}, Force.extend f Γ Δ →
    ∀ p x t, Pf Δ (Force.valid (w.map f) p) 512 →
    Pf Δ (Atoms.EqLogic.active (w.map f) p x (f B)) (2^246) →
    Pf Δ (Atoms.EqLogic.active (w.map f) p t x) 512 →
    ∀ {d : Nat}, (∀ {l} {Ξ : List (HF.Formula l)} {g : Fin m → Fin l},
      Force.extend g Δ Ξ → ∀ q y r, Pf Ξ (Force.valid (w.map (g ∘ f)) q) 512 →
      Pf Ξ (Force.edge (w.map (g ∘ f)) q (g p)) 512 →
      Inside Ξ (w.map (g ∘ f)) (g (f L)) y (2^243) →
      Pf Ξ (memAt (w.map (g ∘ f)) q y (g x)) (2^246) →
      Pf Ξ (.mem y (g (f J))) 0 → Pf Ξ (.mem r (g (f J))) 0 →
      Pf Ξ (Force.valid (w.map (g ∘ f)) r) 512 →
      Pf Ξ (edge (w.map (g ∘ f)) q r) (2^239) →
      Pf Ξ (row (g ∘ f ∘ σ) y r) (2^247) → Pf Ξ .bot d) → Pf Δ .bot (d+2^248)
  agree : ∀ {m} {Δ : List (HF.Formula m)} {f : Fin n → Fin m}, Force.extend f Γ Δ →
    ∀ p x y z r s, Pf Δ (Force.valid (w.map f) p) 512 → Separate Δ (w.map f) (f L) (f B) p →
      Pf Δ (Atoms.EqLogic.active (w.map f) p x (f B)) (2^247) →
      Pf Δ (memAt (w.map f) p y x) (2^247) → Pf Δ (edge (w.map f) p r) 4144 →
      Hit Δ (row (f ∘ σ) y r) 8192 →
      Pf Δ (memAt (w.map f) p z x) (2^247) → Pf Δ (edge (w.map f) p s) 4144 →
      Hit Δ (row (f ∘ σ) z s) 8192 → Pf Δ (eqAt (w.map f) p z y) agreementHeight

theorem Head.map (a : Head Γ w L J B σ) (i : Force.extend f Γ Δ) :
    Head Δ (w.map f) (f L) (f J) (f B) (f ∘ σ) :=
  ⟨a.toSupport.map i,fun j => a.dense (comp i j),fun j => a.agree (comp i j)⟩

theorem Separate.map (a : Separate Γ w L B p) (i : Force.extend f Γ Δ) :
    Separate Δ (w.map f) (f L) (f B) (f p) := fun j => a (comp i j)

def Setup (Ω : List (HF.Formula 1)) : Prop :=
  ∀ {n} {Γ : List (HF.Formula n)} {α : Fin 19 → Fin n},
    Force.extend α (expanded (target (site Ω))) Γ →
    ∀ {U W M}, Universe Γ α U W M → ∀ B,
    Inside Γ (targetSite α) (α 12) B (57+2^120) →
    (∀ {m} {Δ : List (HF.Formula m)} {f : Fin n → Fin m}, Force.extend f Γ Δ →
      ∀ θ J S i P R, Union.Stage Δ (f ∘ α) (f B) θ J →
      Head Δ (targetSite (f ∘ α)) (f (α 12)) J (f B) (selectionSlots (f B) S i P R) →
      Pf Δ .bot (2^251+96)) → Pf Γ .bot (2^251+2^250)

attribute [local irreducible] row tr memAt eqAt Force.valid Force.edge Atoms.EqLogic.active

theorem Head.picks {θ : Fin n} (h : Head Γ (targetSite α) L J B σ)
    (a : Union.Stage Γ α B θ J) (E : Order.EqEnv Γ)
    (table : BoundedName.Table Γ selection σ J C) :
    Picks Γ (targetSite α) L B C := by
  constructor
  · intro m Δ f i p x t vp xb tx d go
    refine pad (h.dense i p x t vp xb tx (d:=2^247+2^222+d) ?_) (by omega)
    intro k Ξ g j q y r vq qp low yx ly lr vr qr source
    have b := comp i j
    have c := activate (a.map b) (table.map b) ly lr vq vr qr source
    let W := Atoms.EqLogic.active (targetSite ((g ∘ f) ∘ α)) q y (g (f C))
    have step := Force.addContext Ξ W
    have l : Force.extend g Δ (W :: Ξ) := fun _ e => .tail _ (j _ e)
    have result := go l q y (Order.extra W vq) (Order.extra W qp)
      (low.map step) (Order.extra W yx) (get List.mem_cons_self)
    exact result.inlineProof c
  · intro m Δ f i p x y z vp hsep xb yx yc zx zc
    let W := Atoms.EqLogic.active ((targetSite α).map f) p y (f C)
    have k := Force.addContext Δ W
    let Q := eqAt ((targetSite α).map f) p z y
    have sm : depth Q ≤ 430 := (Atoms.EqLogic.eqDepth ..).trans (by decide)
    have result : Pf (W::Δ) Q (agreementHeight+2000) := by
      have b := comp i k
      refine read (Q:=Q) (d:=agreementHeight+1000) (w:=(targetSite α).map f) (x:=y) (p:=p) (E.map b) (table.map b)
        (get List.mem_cons_self) sm ?_
      intro l Ξ g j r pr yc'
      have t := comp k j
      have e := comp i t
      have z' := carryActive t zc
      refine read (Q:=rename g Q) (d:=agreementHeight) (E.map e) ((table.map i).map t)
        z' ((depth_rename ..).le.trans sm) ?_
      intro o Φ u a s ps zc'
      have l := comp t a
      have r' : Hit Φ (row (u ∘ (g ∘ ((id ∘ f) ∘ σ))) (u (g y)) (u r)) 8192 :=
        ⟨by rw [←rowMap];exact carry a yc'.pf, by
          rw [←rowMap,depth_rename];exact yc'.size⟩
      unfold Q
      rw [Atoms.EqLogic.renEq,Atoms.EqLogic.renEq]
      exact (h.map i).agree l (u (g p)) (u (g x)) (u (g y)) (u (g z)) (u r) s
        (carryValid l vp) (Separate.map hsep l) (carryActive l xb)
        (carryMem l yx) (carryEdge a pr) r' (carryMem l zx) ps zc'
    exact pad (result.inlineProof yc) (by decide)

/-- The selector is the actual bounded table of first hits. -/
theorem Setup.produce (h : Setup Ω) (paid : closedAtInput selection.rule.sentence ∈ Ω) :
    Produce Ω := by
  intro n Γ α e U W M u B b go
  refine h e u B b ?_
  intro m Δ f i θ J S d P R stage head
  have E := (u.map i).data.low.ground.equality
  refine withSelection (comp e i) paid (u.map i) stage S d P R ?_ ?_
  · intro l Ξ g j C table
    rw [←selectionMap] at table
    exact (head.toSupport.map j).legal (E.map j) table
  · intro l Ξ g j C live table
    rw [←selectionMap] at table
    exact go (comp i j) C live ((head.map j).picks (stage.map j) (E.map j) table)

theorem Setup.choice (h : Setup Ω) (paid : closedAtInput selection.rule.sentence ∈ Ω) :
    Test Ω (closedAt WholenessProof.choiceFormula) :=
  choiceOf (h.produce paid)

end Transversal

end Q5Bounds.Frontend.SetProof.Search.Reflection.Operation.Forward.Joint.Lookup.Listing
end
