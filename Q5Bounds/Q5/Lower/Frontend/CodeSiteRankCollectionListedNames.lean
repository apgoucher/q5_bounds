import Q5Bounds.Q5.Lower.Frontend.CodeSitePowerFullHead
import Q5Bounds.Q5.Lower.Frontend.CodeSitePowerCommonRegistered
import Q5Bounds.Q5.Lower.Frontend.CodeSiteRankCollectionCross

/-! # Names at a smaller regular stage

An old label is its own cut. Lift the diagonal on that label using
the final condition to witness the high history. The entire old
name set then witnesses cleanliness for the final carrier. -/
noncomputable section
namespace Q5Bounds.Frontend.SetProof.Search.Reflection.Operation.Forward.Joint.Lookup.Listing.Collection
open Q5Bounds.Q5.Lower
open LaverWA0 VonNeumannArithmetic
open CodeInduction CodeInduction.ForcedFinish
open SetArithmetic (rename two)
open GraphKit (depth)
open Order.Compose (done Hit Goal ordOfReg memOfIn inOfMem)
open Force (Pf T named get pad ap carry comp)
open Decide
open Measure.Pinned (targetSite validAt)
open Prepared.Bearing.HeadSite (expanded)
open private Line.rename_and from Q5Bounds.Q5.Lower.Frontend.CodeLineTheory
open private NameChild.clean NameChild.family NameChild.carrier NameChild.certified
    NameChild.renFamily NameChild.renCarrier NameChild.atName NameChild.eligible
  from Q5Bounds.Q5.Lower.Frontend.CodeNameChild

variable {n m d : Nat} {Γ : List (HF.Formula n)} {Δ : List (HF.Formula m)}
  {f : Fin n → Fin m} {Ω : List (HF.Formula 1)} {α : Fin 19 → Fin n}
  {W L M S x y z : Fin n}

namespace Cross.Listed
open GraphKit.Orders (carrierF relationF cutF dep_cut dep_relation)
open Prepared.Bearing.HeadSite.PinBuild (readCarrier)
open Prepared.Bearing.HeadSite.Five (names namesMap)
open Greatest.Permutation.Mixed (carryLaw)
open private Line.rename_comp from Q5Bounds.Q5.Lower.Frontend.CodeLineTheory
open private Order.Compose.Joint.Ordinals.inCarrier
  from Q5Bounds.Q5.Lower.Frontend.ForcingCrossTag
open private Power.Recode.Common.diagonal
  from Q5Bounds.Q5.Lower.Frontend.CodeSitePowerCommonLift
open private Prepared.Bearing.HeadSite.Five.fixedLow
  from Q5Bounds.Q5.Lower.Frontend.CodeSiteChooseRight
open private Union.opening from Q5Bounds.Q5.Lower.Frontend.CodeSiteRankUnionStageCutoff
variable {θ C : Fin n}

structure Slice (Γ : List (HF.Formula n)) (α : Fin 19 → Fin n) (W M θ L C S : Fin n) : Prop where
  data : FamilySite.Data Γ (targetSite α) W θ L (α 11) M
  carrier : Pf Γ (Order.describes carrierF C θ) 0
  namesAt : Pf Γ (names S θ) 0
  zone : Power.Recode.Common.Region Γ (targetSite α) θ L (α 11) M
  law : Order.closed n Order.Change.law ∈ Γ

theorem Slice.map (h : Slice Γ α W M θ L C S) (i : Force.extend f Γ Δ) :
    Slice Δ (f ∘ α) (f W) (f M) (f θ) (f L) (f C) (f S) := by
  have a := carry i h.carrier
  have b := carry i h.namesAt
  rw [Order.describes,Line.rename_comp,SetArithmetic.two_map] at a
  rw [namesMap] at b
  exact ⟨h.data.map i,a,b,h.zone.map i,carryLaw i h.law⟩

private theorem fixedCut (a : Slice Γ α W M θ L C S) (lo : Pf Γ (.mem y C) 0) :
    Pf Γ (cutF y θ y) (2^104) := by
  have r := ap (readCarrier (s:=θ) (B:=C) (pad a.carrier (by decide)) y).1 lo
  exact pad (Prepared.Bearing.HeadSite.Five.fixedLow a.data.low.ground
    (pad (ordOfReg a.data.low.reg) (by decide))
    (pad (Hierarchy.FirstHead.inFirst (s:=θ) (x:=y) (y:=y) r) (by decide))) (by decide)

private theorem liftCarrier (a : Slice Γ α W M θ L C S) (lo : Pf Γ (.mem y C) 0)
    (vp : Pf Γ (.mem (α 13) (α 14)) 0) : Pf Γ (.mem y (α 14)) T := by
  have st := Power.Recode.Common.diagonal (r:=α 13) a.zone (pad vp (by decide))
  have i := Union.opening st
  have k := a.map i
  have r := pad (ap (readCarrier (s:=θ.succ) (B:=C.succ)
    (pad k.carrier (by decide)) y.succ).1 (carry i lo)) (show 155 ≤ 5318 by decide)
  have z := Power.Recode.Common.raiseAt (g:=0) (t:=(α 13).succ)
    k.zone.lo k.zone.hi k.zone.env k.zone.lt k.law st.opened r r r (fixedCut k (carry i lo))
  have q := ap (readCarrier (s:=(α 11).succ) (B:=(α 14).succ)
    (pad k.data.carrier (by decide)) y.succ).2 z
  exact pad (st.elim (p:=.mem y (α 14)) (done q) (of_decide_eq_true rfl)) (by decide)

private theorem labelUp (e : Force.extend α (expanded (target (site Ω))) Γ)
    (a : Slice Γ α W M θ L C S)
    (nx : Pf Γ (.mem x S) 0) (r : Pf Γ (entry x y z) 0) :
    Pf Γ (Live.label (α 14) z) (3*T+200) := by
  let P := doubleton 0 0 z.succ
  have i := Order.added P Γ
  have a' := a.map i
  have y₀ := Order.Compose.Joint.Ordinals.inCarrier
    (x:=x.succ) (u:=y.succ) (z:=z.succ) (y:=0) (a:=θ.succ) (S:=S.succ) (w:=C.succ)
    (pad a'.namesAt (by decide)) (pad a'.carrier (by decide)) (pad (carry i nx) (by decide))
    (pad (carry i r) (by decide)) (get List.mem_cons_self)
  let Q := HF.Formula.mem 0 C.succ
  let R := HF.Formula.mem (α 13).succ (α 14).succ
  have j := Force.addContext (P :: Γ.map (rename Fin.succ)) Q
  have k := Force.addContext (Q :: P :: Γ.map (rename Fin.succ)) R
  have t := liftCarrier (y:=0) (a'.map (comp j k))
    (get (.tail _ List.mem_cons_self)) (get List.mem_cons_self)
  have v := (t.inlineProof (validAt (comp e (comp i j)))).inlineProof y₀
  exact v.impI.allI.enlarge (of_decide_eq_true rfl) (by unfold T; omega)

private theorem cleanUp (e : Force.extend α (expanded (target (site Ω))) Γ)
    (a : Slice Γ α W M θ L C S) :
    Pf Γ (NameChild.clean (α 14) S) (4*T) := by
  let P := HF.Formula.mem 0 S.succ
  let Δ := P :: Γ.map (rename Fin.succ)
  let Θ := Δ.map (rename Fin.succ)
  let Ξ := entry (2 : Fin (n+3)) 1 0 :: Θ.map (rename Fin.succ)
  have i := Order.added P Γ
  have j : Force.extend Fin.succ Δ Θ := fun _ h => List.mem_map_of_mem h
  have k : Force.extend Fin.succ Θ Ξ := fun _ h => .tail _ (List.mem_map_of_mem h)
  have f := comp i (comp j k)
  have m : Pf Ξ (.mem 2 S.succ.succ.succ) 0 :=
    carry (comp j k) (get (u:=P) List.mem_cons_self)
  have a' := a.map f
  have r : Pf Ξ (entry 2 1 0) 0 := get List.mem_cons_self
  have ch := NameChild.ofEntry (x:=2) (y:=1) (c:=0) a'.data.low.ground
    (ordOfReg a'.data.low.reg) a'.namesAt (pad m (by decide)) (pad r (by decide))
  have ok := labelUp (x:=2) (y:=1) (z:=0) (comp e f) a' m r
  have goal : Goal Γ (NameChild.clean (α 14) S) (3*T+240) :=
    ((done ch).leftRight (done ok)).imp.all.all.imp.all
  exact pad (goal (of_decide_eq_true rfl)) (by decide)

theorem inside (a : Slice Γ α W M θ L C S) (nx : Pf Γ (.mem x S) d) :
    Pf Γ (.mem x L) (max d T + 300) := by
  have h := (NameChild.atName a.namesAt x).left.ap nx
  exact pad (memOfIn a.data.low.layer.unif a.data.low.lev h.left.pf) (by unfold T; omega)

theorem live (e : Force.extend α (expanded (target (site Ω))) Γ)
    (a : Slice Γ α W M θ L C S) (nx : Pf Γ (.mem x S) T) :
    Pf Γ (named (targetSite α) x) (5*T) := by
  have h := (NameChild.atName a.data.names x).right
  have lo := CheckRank.memberIn a.data.low a.data.high a.data.rise (inside a nx)
  have cl := cleanUp e a
  have fam : Goal Γ (NameChild.family x (α 14)) (4*T+36) := by
    refine Goal.witness (P:=andF (.mem x.succ 0) (NameChild.clean (α 14).succ 0)) S ?_
    rw [Line.rename_and]
    exact (done nx).leftRight (done cl)
  have witness : Goal Γ (NameChild.certified x (α 11)) (4*T+72) := by
    refine Goal.witness (P:=andF (NameChild.carrier 0 (α 11).succ) (NameChild.family x.succ 0))
      (α 14) ?_
    rw [Line.rename_and,NameChild.renCarrier,NameChild.renFamily]
    exact (done a.data.carrier).leftRight fam
  have yes := ((done (inOfMem a.data.high.lev lo)).leftRight witness) h.assume.size
  exact pad (ap h.pf yes) (by decide)

end Cross.Listed

end Q5Bounds.Frontend.SetProof.Search.Reflection.Operation.Forward.Joint.Lookup.Listing.Collection
end
