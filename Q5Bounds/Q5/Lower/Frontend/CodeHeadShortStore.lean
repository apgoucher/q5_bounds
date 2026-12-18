import Q5Bounds.Q5.Lower.Frontend.CodeHeadShortTable

/-! # Recording the comparison at its own projection -/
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

namespace Comparison
open Search.Reflection.Operation.Forward.Joint
open Search.Reflection.Operation.Forward.Joint.Lookup.Listing
open GraphKit (depth_and depth_ex)
open Order.Compose (Hit Goal done)
open private Line.rename_and Line.rename_ex from Q5Bounds.Q5.Lower.Frontend.CodeLineTheory
variable {j k u' v' g a' b' : Fin n}
local notation "op" => VonNeumannArithmetic.ordered

/-- The check of any pair from X×F is active in the check of the
product bound. This is precisely the child required by the tag space. -/
private theorem productMember (g : Normal.Bounds Γ w X F I V H L)
    (left : Pf Γ (.mem x X) 512) (right : Pf Γ (.mem y F) 512) (xy : Pf Γ (op x y s) 0) :
    Pf Γ (.mem s I) 1600 := by
  let Θ := HF.Formula.mem x X :: HF.Formula.mem y F :: Γ
  have k : Force.extend id Γ Θ := Atoms.EqLogic.keep fun _ h => .tail _ (.tail _ h)
  have ok := g.pairs k x y s (get List.mem_cons_self) (get (.tail _ List.mem_cons_self))
    (pad (Order.extra _ (Order.extra _ xy)) (by decide))
  exact pad ((ok.inlineProof (Order.extra _ left)).inlineProof right) (by decide)

theorem tagged (g : Normal.Bounds Γ w X F I V H L) (C : Rules Γ w)
    (vp : Pf Γ (Force.valid w p) 512) (left : Pf Γ (.mem x X) 512)
    (right : Pf Γ (.mem y F) 512) (xy : Pf Γ (op x y s) 0) (ck : Pf Γ (checkAt c s) 0)
    (one : Pf Γ (doubleton p p l) 0) (pair : Pf Γ (op c l r) 0) :
    Pf Γ (.mem r H) (2^245) := by
  let M := HF.Formula.mem s I
  let P := Atoms.EqLogic.active w p c V
  have i := Force.addContext Γ M
  have j := Force.addContext Γ P
  have T := C.map i
  have tag : Pf (M :: Γ) P (2^244+1289) := Decide.Graph.realiseAt w p T.E T.pair T.zero T.uniq
    (pad (Order.extra _ g.checked) (by decide)) (get List.mem_cons_self)
    (pad (Order.extra _ ck) (by decide))
  have h := g.tags j c p l r (Order.extra P vp) (get List.mem_cons_self)
    (Order.extra P one) (Order.extra P pair)
  exact pad (h.inlineProof (tag.inlineProof (productMember g left right xy))) (by decide)

private theorem activate (g : Normal.Bounds Γ w F F I V H L) (C : Rules Γ w)
    (tbl : Table Γ test (args w W F κ) H B)
    (vp : Pf Γ (Force.valid w p) 512) (h : Arc Γ w W F κ p x y (2^248+1000000))
    (xy : Pf Γ (op x y s) 0) (ck : Pf Γ (checkAt c s) 0)
    (one : Pf Γ (doubleton p p l) 0) (pair : Pf Γ (op c l r) 0) :
    Pf Γ (Atoms.EqLogic.active w p c B) (2^248+2^246) := by
  have m := tagged g C vp h.left h.right xy ck one pair
  have ok := includeRow h vp xy ck one pair
  rw [←atRow] at ok
  have e := Decide.Graph.entryIntro pair (tbl.put m ok)
  exact pad (Filter.activateAt vp vp (pad (ap (C.O.refl p) vp) (by decide))
    one e (by decide)) (by decide)

theorem put (g : Normal.Bounds Γ w F F I V H L) (C : Rules Γ w)
    (tbl : Table Γ test (args w W F κ) H B)
    (vp : Pf Γ (Force.valid w p) 512) (h : Arc Γ w W F κ p x y (2^248+1000000))
    (xy : Pf Γ (op x y s) 0) (ck : Pf Γ (checkAt c s) 0) :
    Pf Γ (Atoms.EqLogic.active w p c B) (2^248+2^247) := by
  have small := (Atoms.EqLogic.activeDepth w p c B).trans (by decide : _ ≤ 256)
  refine pad (Atoms.Equation.openOne (e:=2^248+2^246+48) (Atoms.Equation.makeSet C.pair p p)
    (of_decide_eq_true rfl) small ?_) (by decide)
  intro Δ j tag
  refine pad (Atoms.Equation.openOne (e:=2^248+2^246) (Order.makePairs (carryPair j C.pair) c.succ 0)
    (of_decide_eq_true rfl) ((depth_rename ..).le.trans small) ?_) (by decide)
  intro Θ k o
  have jk := comp j k
  have tb := tbl.map jk
  rw [params] at tb
  have xy' : Pf Θ (op x.succ.succ y.succ.succ s.succ.succ) 0 := carry jk xy
  have tag' : Pf Θ (doubleton p.succ.succ p.succ.succ 1) 0 := carry k tag
  rw [Line.rename_comp]
  have ck' := carryCheck jk ck
  exact activate (g.map jk) (C.map jk) tb (carryValid jk vp) (h.map jk)
    xy' ck' tag' o

theorem write (g : Normal.Bounds Γ w F F I V H L) (C : Rules Γ w)
    (tbl : Table Γ test (args w W F κ) H B) : Write Γ w W F κ B := by
  intro m Δ f j p x y vp h l' Ξ i k s c xy ck
  have jk := comp j k
  have tb := tbl.map jk
  rw [params] at tb
  have h' := h.map k
  have v := carryValid k vp
  exact put (g.map jk) (C.map jk) tb v h' xy ck
end Comparison
end Short
end Dependent.Transition
end Q5Bounds.Frontend.SetProof.HeadForcing
end

