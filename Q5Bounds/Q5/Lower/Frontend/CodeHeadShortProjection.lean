import Q5Bounds.Q5.Lower.Frontend.CodeHeadShortCover

/-! # The two projections of a forced Kuratowski pair -/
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
namespace Inject
open Normal
open Decide (carryNotEq carryNotMem denyEq denyMem)
variable {v u r x c l : Fin n}
attribute [local irreducible] Q5Bounds.Choice.SetForcing.Atomic.translate

/-- The first coordinates have already been identified. One
second coordinate belongs to the other's doubleton, and conversely. -/
private theorem last (A : Foundation.Data Γ w) (O : Force.Preorder Γ w)
    (vp : Pf Γ (Force.valid w p) 512)
    (first : Pf Γ (eqAt w p x a) (2^248+20000))
    (hx : Pf Γ (doubleAt w p x y v) (2^248+20000))
    (ha : Pf Γ (doubleAt w p a b u) (2^248+20000))
    (hy : Pf Γ (memAt w p y u) (2^248+20000))
    (hb : Pf Γ (memAt w p b v) (2^248+20000)) :
    Pf Γ (eqAt w p y b) (2^248+30000) := by
  unfold eqAt
  refine pad (Decide.regular (d:=2^248+29000) (σ:=two y b) A vp (.eq 0 1) (by decide) ?_) (by decide)
  intro m Δ f i q vq qp no
  rw [SetArithmetic.two_map] at no
  have l := dropDouble i O vp vq qp ha
  have m' := lower (A.map i) (carryValid i vp) vq qp (carryMem i hy)
  refine pad (splitMember (e:=2^248+28000) (A.map i) (O.map i) vq l m' ?_) (by decide)
  intro j Ξ g k r vr rq split
  have ik := comp i k
  have neg := carryNotEq (w:=w.map f) (p:=q) (x:=f y) (y:=f b) k no
  rcases split with ya | yb
  · have op := O.map ik
    have B := A.map ik
    have hq := carryValid k vq
    have hp := carryValid ik vp
    have pq := carryEdge k qp
    have rp := chainJoin op hp hq vr rq pq
    have xa := B.lowerEq hp vr rp (carryEq ik first)
    have ax := flipEq B vr xa
    have yx := ap (ap (ap (B.here.trans _ _ _ _) vr) ya) ax
    have l' := dropDouble ik O vp vr rp hx
    have m'' := lower B hp vr rp (carryMem ik hb)
    refine pad (splitMember (e:=2^248+26000) B op vr l' m'' ?_) (by decide)
    intro j' Θ t s w' vw wr split'
    have C := B.map s
    have hq' := carryValid s hq
    have hr := carryValid s vr
    have rw' := carryEdge s rq
    have wq := chainJoin (op.map s) hq' hr vw wr rw'
    have no' := carryNotEq s neg
    rcases split' with bx | by'
    · have xy := C.lowerEq hr vw wr (carryEq s yx)
      have yes := ap (ap (ap (C.here.trans _ _ _ _) vw) xy) (C.symmetry vw bx)
      exact pad (denyEq vw wq no' yes) (by decide)
    · exact pad (denyEq vw wq no' (C.symmetry vw by')) (by decide)
  · exact pad (denyEq vr rq neg yb) (by decide)

structure Parts (Γ : List (HF.Formula n)) (w : Site n) (p x y z s t : Fin n) : Prop where
  one : Pf Γ (doubleAt w p x x s) (2^248+1000)
  both : Pf Γ (doubleAt w p x y t) (2^248+1000)
  outer : Pf Γ (doubleAt w p s t z) (2^248+1000)

theorem Parts.into (A : Foundation.Data Γ w) (O : Force.Preorder Γ w)
    (vp : Pf Γ (Force.valid w p) 512)
    (left : Parts Γ w p x y z s t) (right : Parts Γ w p a b z u v) :
    Pf Γ (memAt w p y v) (2^248+20000) := by
  have mem := hasMember A O vp left.outer (.inr rfl)
  have hit := hasMember A O vp left.both (.inr rfl)
  exact pad (covered (d:=2^248+1600) A O vp (pad right.outer (by decide))
    (pad right.one (by decide)) (pad right.both (by decide))
    (pad mem (by decide)) (pad hit (by decide))) (by decide)

/-- A common outer name gives both coordinate equalities. -/
theorem unique (A : Foundation.Data Γ w) (O : Force.Preorder Γ w)
    (vp : Pf Γ (Force.valid w p) 512)
    (left : Parts Γ w p x y z s t) (right : Parts Γ w p a b z u v) :
    Pf Γ (eqAt w p x a) (2^248+30000) ∧ Pf Γ (eqAt w p y b) (2^248+30000) := by
  have mem := hasMember A O vp right.outer (.inl rfl)
  have aa := hasMember A O vp left.one (.inl rfl)
  have ab := hasMember A O vp left.both (.inl rfl)
  have hit := common (d:=2^248+1600) A O vp (pad left.outer (by decide))
    (pad mem (by decide)) (pad aa (by decide)) (pad ab (by decide))
  have first := pad (singleton A O vp right.one hit) (show _ ≤ 2^248+20000 by decide)
  exact ⟨pad first (by decide),last A O vp first (pad left.both (by decide))
    (pad right.both (by decide)) (Parts.into A O vp left right) (Parts.into A O vp right left)⟩

end Inject
end Short
end Dependent.Transition
end Q5Bounds.Frontend.SetProof.HeadForcing
end

