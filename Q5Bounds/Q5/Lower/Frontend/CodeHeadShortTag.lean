import Q5Bounds.Q5.Lower.Frontend.CodeHeadShortInject

/-! # Ground data for the two singleton-tagged names

An entry is published at its head by checking only the ground pair,
then using its activation. The comparison test records what happens
to every common extension in the larger order. -/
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
attribute [local irreducible] Q5Bounds.Choice.SetForcing.Atomic.translate

structure Rules (Γ : List (HF.Formula n)) (w : Site n) : Prop where
  A : Foundation.Data Γ w
  O : Force.Preorder Γ w
  E : Order.EqEnv Γ
  pair : Order.pairLaw n ∈ Γ
  zero : Pf Γ (ex (empty 0)) 512
  uniq : Decide.CheckUnique.Small Γ
  checks : Checks Γ

theorem Rules.map (C : Rules Γ w) (j : Force.extend f Γ Δ) : Rules Δ (w.map f) :=
  ⟨C.A.map j,C.O.map j,C.E.map j,carryPair j C.pair,carry j C.zero,Decide.CheckUnique.Small.map C.uniq j,C.checks.map j⟩

/-- The tag is witnessed by the activated check of the actual ordered pair. -/
def Posts (Γ : List (HF.Formula n)) (w : Site n) (p R x y : Fin n) : Prop :=
  ∀ {m} {Δ : List (HF.Formula m)} {f : Fin n → Fin m}, Force.extend f Γ Δ →
    ∀ r c, Pf Δ (ordered (f x) (f y) r) 0 → Pf Δ (checkAt c r) 0 →
    Pf Δ (Atoms.EqLogic.active (w.map f) (f p) c (f R)) (2^248 + 2^247)

theorem Posts.link (post : Posts Γ w p R x y) (C : Rules Γ w)
    (vp : Pf Γ (Force.valid w p) 512) (ca : Pf Γ (checkAt a x) 512)
    (cb : Pf Γ (checkAt b y) 512) : Pf Γ (Link w p R a b) (2^249) := by
  have sz : depth (Link w p R a b) ≤ 256 :=
    (Source.Forcing.Realize.Critical.forceDepth (entry (0:Fin 3) 1 2) p
      w.carrier w.order (three R a b)).trans (by decide +kernel)
  refine pad (Atoms.Equation.openOne (e:=2^249-48) (Order.makePairs C.pair x y)
    (of_decide_eq_true rfl) sz ?_) (by decide)
  intro Δ j pr
  refine pad (withCheck (d:=2^249-96) (C.checks.map j) 0
    (Order.room ((depth_rename ..).le.trans (sz.trans (by decide)))) ?_) (by decide)
  intro l Θ g k c cc
  rw [Line.rename_comp]
  unfold Link tr
  rw [Hierarchy.FirstHead.renameAtomic,SetArithmetic.three_map]
  have jk := comp j k
  have v := carryValid jk vp
  have pair : Pf Θ (ordered (g x.succ) (g y.succ) (g 0)) 0 := carry k pr
  have u := post jk (g 0) c pair cc
  have D := C.map jk
  have checked := Inject.checkPair D.A D.E D.O D.pair D.zero D.uniq v
    (carryCheck jk ca) (carryCheck jk cb) (pad cc (by decide)) (pad pair (by decide))
  exact pad (Transition.link D.A D.O v checked (Decide.childMember D.A v u)) (by decide)

/-- The lower condition lies below the projection of the listed value. -/
def Admits (Γ : List (HF.Formula n)) (w : Site n) (κ p x : Fin n) (d : Nat) : Prop :=
  ∃ v, Pf Γ (cutF x κ v) 512 ∧ Pf Γ (Force.valid w v) 512 ∧ Pf Γ (edge w p v) d

structure Arc (Γ : List (HF.Formula n)) (w W : Site n) (F κ p x y : Fin n) (d : Nat) : Prop where
  left : Pf Γ (.mem x F) 512
  right : Pf Γ (.mem y F) 512
  first : Admits Γ w κ p x d
  second : Admits Γ w κ p y d
  below : ∀ {m} {Δ : List (HF.Formula m)} {f : Fin n → Fin m}, Force.extend f Γ Δ →
    ∀ r, Pf Δ (Force.valid (W.map f) r) 512 → Pf Δ (edge (W.map f) r (f x)) 512 →
    Pf Δ (edge (W.map f) r (f p)) 512 → Pf Δ (edge (W.map f) r (f y)) d

theorem Admits.map (u : Admits Γ w κ p x d) (j : Force.extend f Γ Δ) :
    Admits Δ (w.map f) (f κ) (f p) (f x) d := by
  obtain ⟨v,c,h,e⟩ := u
  have c' := carry j c
  rw [Order.Compose.renCut] at c'
  exact ⟨f v,c',carryValid j h,carryEdge j e⟩

theorem Arc.map (u : Arc Γ w W F κ p x y d) (j : Force.extend f Γ Δ) :
    Arc Δ (w.map f) (W.map f) (f F) (f κ) (f p) (f x) (f y) d :=
  ⟨carry j u.left,carry j u.right,u.first.map j,u.second.map j,fun k => u.below (comp j k)⟩

def Write (Γ : List (HF.Formula n)) (w W : Site n) (F κ B : Fin n) : Prop :=
  ∀ {m} {Δ : List (HF.Formula m)} {f : Fin n → Fin m}, Force.extend f Γ Δ →
    ∀ p x y, Pf Δ (Force.valid (w.map f) p) 512 →
      Arc Δ (w.map f) (W.map f) (f F) (f κ) p x y (2^248+1000000) →
      Posts Δ (w.map f) p (f B) x y
end Short
end Dependent.Transition
end Q5Bounds.Frontend.SetProof.HeadForcing
end

