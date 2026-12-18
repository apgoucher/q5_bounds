import Q5Bounds.Q5.Lower.Frontend.CodeSiteRankCollectionRoomSpec
import Q5Bounds.Q5.Lower.Frontend.CodeSiteChooseRight

/-! # The three old site components are subsets of the separating level -/
noncomputable section
namespace Q5Bounds.Frontend.SetProof.Search.Reflection.Operation.Forward.Joint.Lookup.Listing.Collection.Cross
open Q5Bounds.Q5.Lower
open LaverWA0 VonNeumannArithmetic
open CodeInduction CodeInduction.ForcedFinish
open SetArithmetic (rename two three)
open GraphKit (depth depth_and depth_ex depth_rename)
open Order.Compose (Hit Goal done iffF sub)
open Force (Pf K T Site get ap pad carry comp)
open private Line.rename_and Line.rename_comp Line.rename_ex
  from Q5Bounds.Q5.Lower.Frontend.CodeLineTheory
open private GraphKit.Table.testF from Q5Bounds.Q5.Lower.GraphTable
open Greatest.Permutation (pairInj openPair changeFirst)
open Greatest.Permutation.Reverse (pairClosure pairClosureOf)
open Q5Bounds.Choice.SetForcing (atomic)
open Q5Bounds.Choice.SetForcing.Atomic (five mapFive)
open GraphKit.Table (hasF specF specF_depth)
open Measure.Pinned
local notation "op" => VonNeumannArithmetic.ordered
variable {n m d e : Nat} {Γ : List (HF.Formula n)} {Δ : List (HF.Formula m)}
  {f : Fin n → Fin m} {φ : HF.Formula 5} {E : Site n}
  {C D L X Y p x y u w : Fin n}

namespace AtomicTable
open Order.Compose (memOfIn)
open GraphKit.Orders (edgeF)
open Prepared.Bearing.HeadSite (expanded)
open private Prepared.Bearing.HeadSite.Five.inRank
  from Q5Bounds.Q5.Lower.Frontend.CodeSiteChooseRight
open private Decide.NameChild.atName Decide.NameChild.eligible
  from Q5Bounds.Q5.Lower.Frontend.CodeNameChild
open private Order.spec from Q5Bounds.Q5.Lower.Frontend.CodeSetOrderRead
open private setupLaws from Q5Bounds.Q5.Lower.Frontend.CodeSetupFacts
variable {Ω : List (HF.Formula 1)} {α : Fin 19 → Fin n}
  {W M S b : Fin n}

private theorem carrierBound (a : Domain Γ α W M L S) : Pf Γ (sub (α 3) L) (2^234) := by
  have k := a.map (Order.added (.mem 0 (α 3).succ) Γ)
  have l := Prepared.Bearing.HeadSite.Five.inRank (D:=(α 3).succ) (s:=(α 9).succ) (y:=0)
    (pad k.carrier (by decide)) (get List.mem_cons_self)
  have v := memOfIn k.data.low.layer.unif k.data.low.lev l
  exact pad ((done v).imp.all (of_decide_eq_true rfl)) (by decide)

private theorem namesBound (a : Domain Γ α W M L S) : Pf Γ (sub S L) (2^234) := by
  have k := a.map (Order.added (.mem 0 S.succ) Γ)
  have l := (Decide.NameChild.atName k.namesAt 0).left.ap (get (d:=0) List.mem_cons_self)
  have v := memOfIn k.data.low.layer.unif k.data.low.lev l.left.pf
  exact pad ((done v).imp.all (of_decide_eq_true rfl)) (by decide)

private theorem edgeIn (a : Decide.CheckRank.Frame Γ b L) (c : Pf Γ (pairClosure L) (2^222))
    (r : Pf Γ (rename (two w b) edgeF) 155) : Pf Γ (.mem w L) (2^222+106) := by
  rw [Order.renameEdge] at r
  let q := Order.body b w
  have t := Hit.mk r ((Order.bodyDepth b w).trans (by decide))
  have k := comp (Order.added (ex q) Γ) (Order.added q _)
  have v := t.opened.opened
  have u := a.map k
  have i := memOfIn u.layer.unif u.lev (Hierarchy.FirstHead.inFirst v.right.left.pf)
  have j := memOfIn u.layer.unif u.lev (Hierarchy.FirstHead.inFirst v.right.right.pf)
  have h : Hit _ (pairClosure L.succ.succ) (2^222) := ⟨carry k c,of_decide_eq_true rfl⟩
  have z : Hit _ ((op 1 0 w.succ.succ).imp ((HF.Formula.mem 1 L.succ.succ).imp
      ((HF.Formula.mem 0 L.succ.succ).imp (.mem w.succ.succ L.succ.succ)))) (2^222+6) :=
    ((h.atSlot 1).atSlot 0).atSlot w.succ.succ
  have l := (((z.ap v.left.pf).ap i).ap j).pf
  have m := t.opened.pf.exE (q:=.mem w.succ L.succ) l
    (Order.room t.opened.size) (of_decide_eq_true rfl)
  exact pad (t.pf.exE (q:=.mem w L) m (Order.room t.size) (of_decide_eq_true rfl)) (by decide)

private theorem orderBound (a : Decide.CheckRank.Frame Γ b L)
    (c : Pf Γ (pairClosure L) (2^220+80)) (desc : Pf Γ (Order.describes edgeF D b) 0) :
    Pf Γ (sub D L) (2^234) := by
  have k := Order.added (.mem 0 D.succ) Γ
  have h := carry k desc
  rw [Order.describes,Line.rename_comp,SetArithmetic.two_map] at h
  have l := (Order.spec (P:=edgeF) (C:=D.succ) (s:=b.succ)
    (pad h (by decide)) 0 GraphKit.Orders.dep_edge).1
  have t := edgeIn (w:=0) (a.map k) (pad (carry k c) (by decide))
    (ap l (get (d:=0) List.mem_cons_self))
  exact pad ((done t).imp.all (of_decide_eq_true rfl)) (by decide)

theorem bounds (e : Force.extend α (expanded (target (site Ω))) Γ)
    (a : Domain Γ α W M L S) (desc : Pf Γ (Order.describes edgeF D (α 9)) 0) :
    Bounds Γ (sourceSite α D S) L := by
  let Λ := Prepared.Bearing.HeadSite.Five.initial (site Ω)
  have laws := (setupLaws Λ).map (comp (Select.headExtension (setupTheory Λ)) e)
  have c := pairClosureOf a.data.low laws.pair (Decide.NumberCases.obtainZero laws.nums.seed)
  exact ⟨a.data.low.ground.equality,laws.pair,pad c (by decide),
    carrierBound a,orderBound a.data.low c desc,namesBound a⟩

end AtomicTable
end Q5Bounds.Frontend.SetProof.Search.Reflection.Operation.Forward.Joint.Lookup.Listing.Collection.Cross
end
