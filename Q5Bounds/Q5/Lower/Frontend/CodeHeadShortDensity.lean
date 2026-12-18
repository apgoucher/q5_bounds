import Q5Bounds.Q5.Lower.Frontend.CodeHeadShortProjected

/-! # Publishing the actual projected row and covering the density premise -/
set_option pp.maxSteps 2500
noncomputable section
namespace Q5Bounds.Frontend.SetProof.HeadForcing
open Q5Bounds.Q5.Lower
open LaverWA0 VonNeumannArithmetic
open CodeInduction CodeInduction.ForcedFinish
open SetArithmetic (rename two three)
open GraphKit (depth)
open Force (Pf K Site get pad ap carry comp checkAt edge carryEdge carryValid)
open Atoms.EqLogic (eqAt memAt carryEq carryActive)
open Foundation (carryMem)
open GraphCollect.Assemble.Gap.Early.Index.DC.First
open Q5Bounds.Theory (ordinalFormula)
open Q5Bounds.Choice (seqFormula)
open Decide (carryCheck)
open Decide.Graph (carryPair)
open Search.Reflection.Operation.Forward.Joint.Lookup.Listing.BoundedName (Table)
open private lower from Q5Bounds.Q5.Lower.Frontend.CodeSiteRankDown
namespace Dependent.Transition
variable {n m d h e : Nat} {Γ : List (HF.Formula n)} {Δ : List (HF.Formula m)}
  {w : Site n} {f : Fin n → Fin m}
  {p q z s i κ I X Y R B V H L U J T t b y a : Fin n}

namespace Short
open GraphKit.Orders (cutF)
open GraphKit (depth_rename)
open private Line.rename_comp from Q5Bounds.Q5.Lower.Frontend.CodeLineTheory
variable {W : Site n} {v u r x c l F : Fin n}

namespace Projected
open Search.Reflection.Operation.Forward.Joint
open Search.Reflection.Operation.Forward.Joint.Lookup.Listing
open GraphKit (depth_and depth_ex)
open Order.Compose (Hit Goal done)
open private Line.rename_and Line.rename_ex from Q5Bounds.Q5.Lower.Frontend.CodeLineTheory
variable {j k u' v' g a' b' : Fin n}
local notation "op" => VonNeumannArithmetic.ordered

private theorem activate (g : Normal.Bounds Γ w I F J V H L) (C : Rules Γ w)
    (tbl : Table Γ test (args w I F R κ) H T)
    (h : Fact Γ w I F R κ p x y)
    (xy : Pf Γ (op x y s) 0) (ck : Pf Γ (checkAt c s) 0)
    (one : Pf Γ (doubleton p p l) 0) (pair : Pf Γ (op c l r) 0) :
    Pf Γ (Atoms.EqLogic.active w p c T) (2^246) := by
  have m := Comparison.tagged g C h.valid h.ix h.member xy ck one pair
  have ok := includeRow h xy ck one pair
  rw [←atRow] at ok
  have e := Decide.Graph.entryIntro pair (tbl.put m ok)
  exact pad (Filter.activateAt h.valid h.valid (pad (ap (C.O.refl p) h.valid) (by decide))
    one e (by decide)) (by decide)

theorem put (g : Normal.Bounds Γ w I F J V H L) (C : Rules Γ w)
    (tbl : Table Γ test (args w I F R κ) H T)
    (h : Fact Γ w I F R κ p x y)
    (xy : Pf Γ (op x y s) 0) (ck : Pf Γ (checkAt c s) 0) :
    Pf Γ (Atoms.EqLogic.active w p c T) (2^247) := by
  have small := (Atoms.EqLogic.activeDepth w p c T).trans (by decide : _ ≤ 256)
  refine pad (Atoms.Equation.openOne (e:=2^246+48) (Atoms.Equation.makeSet C.pair p p)
    (of_decide_eq_true rfl) small ?_) (by decide)
  intro Δ j tag
  refine pad (Atoms.Equation.openOne (e:=2^246) (Order.makePairs (carryPair j C.pair) c.succ 0)
    (of_decide_eq_true rfl) ((depth_rename ..).le.trans small) ?_) (by decide)
  intro Θ k o
  have jk := comp j k
  have tb := tbl.map jk
  rw [params] at tb
  have xy' : Pf Θ (op x.succ.succ y.succ.succ s.succ.succ) 0 := carry jk xy
  have tag' : Pf Θ (doubleton p.succ.succ p.succ.succ 1) 0 := carry k tag
  rw [Line.rename_comp]
  have ck' := carryCheck jk ck
  exact activate (g.map jk) (C.map jk) tb (h.map jk)
    xy' ck' tag' o

theorem post (g : Normal.Bounds Γ w I F J V H L) (C : Rules Γ w)
    (tbl : Table Γ test (args w I F R κ) H T)
    (h : Fact Γ w I F R κ p x y) : Posts Γ w p T x y := by
  intro m Δ f j s c xy ck
  have tb := tbl.map j
  rw [params] at tb
  exact pad (put (g.map j) (C.map j) tb (h.map j) xy ck) (by decide)

/-- Density in the later ground order, before any projected tags are made. -/
def Dense (Γ : List (HF.Formula n)) (W : Site n) (I F R : Fin n) : Prop :=
  ∀ {m} {Δ : List (HF.Formula m)} {f : Fin n → Fin m}, Force.extend f Γ Δ →
    ∀ x z, Pf Δ (.mem x (f I)) 24 → Pf Δ (.mem z (f F)) 512 →
      ∀ {e : Nat}, (∀ {l} {Ξ : List (HF.Formula l)} {g : Fin m → Fin l}, Force.extend g Δ Ξ →
        ∀ y, Pf Ξ (.mem y (g (f F))) 512 → Pf Ξ (entry (g (f R)) (g x) y) 512 →
          Pf Ξ (edge (W.map (g ∘ f)) y (g z)) (2^245) → Pf Ξ .bot e) →
      Pf Δ .bot (max (2^249) e + 2^242)

/-- A stronger cone condition cuts to a stronger head. -/
def Projects (Γ : List (HF.Formula n)) (w W : Site n) (F κ : Fin n) : Prop :=
  ∀ {m} {Δ : List (HF.Formula m)} {f : Fin n → Fin m}, Force.extend f Γ Δ →
    ∀ v z y, Pf Δ (Force.valid (w.map f) v) 512 → Pf Δ (.mem z (f F)) 512 →
      Pf Δ (cutF z (f κ) v) 512 → Pf Δ (.mem y (f F)) 512 → Pf Δ (edge (W.map f) y z) (2^245) →
      ∀ {e : Nat}, (∀ {l} {Ξ : List (HF.Formula l)} {g : Fin m → Fin l}, Force.extend g Δ Ξ →
        ∀ q, Pf Ξ (Force.valid (w.map (g ∘ f)) q) 512 →
          Pf Ξ (edge (w.map (g ∘ f)) q (g v)) 512 → Pf Ξ (cutF (g y) (g (f κ)) q) 512 →
          Pf Ξ (Force.valid (W.map (g ∘ f)) (g y)) 512 →
          Pf Ξ (Force.valid (W.map (g ∘ f)) (g z)) 512 → Pf Ξ .bot e) →
      Pf Δ .bot (max (2^249) e + 2^242)

theorem density (g : Normal.Bounds Γ w I F J V H L) (C : Rules Γ w)
    (tbl : Table Γ test (args w I F R κ) H T)
    (rows : Dense Γ W I F R) (proj : Projects Γ w W F κ) : Density Γ w W I F T κ := by
  intro m Δ f j x v z hx vv hz cut e go
  refine pad (rows (e:=max (2^249) e+2^242) j x z hx hz ?_) (by omega)
  intro l Ξ h k y hy xy yz
  have jk := comp j k
  have cv := carry k cut
  rw [Order.Compose.renCut] at cv
  have hv := carryValid k vv
  refine proj (e:=e) jk (h v) (h z) y hv (carry k hz) cv hy yz ?_
  intro o Λ α i q vq qv new vu vz
  have all := comp jk i
  have ki := comp k i
  have tb := tbl.map all
  rw [params] at tb
  have member := carry i hy
  have fact : Fact Λ (w.map (α ∘ h ∘ f)) (α (h (f I))) (α (h (f F))) (α (h (f R)))
      (α (h (f κ))) q (α (h x)) (α y) :=
    ⟨vq,pad (carry ki hx) (by decide),member,new,carry i xy⟩
  have step := carryEdge i yz
  exact go ki q (α y) vq qv member new vu vz step (post (g.map all) (C.map all) tb fact)
end Projected
end Short
end Dependent.Transition
end Q5Bounds.Frontend.SetProof.HeadForcing
end

