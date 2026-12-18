import Q5Bounds.Q5.Lower.Frontend.CodeSiteRankCollectionRoomRead

/-! # Every triple of a condition and two names fits in the old level -/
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
open Greatest.Permutation (openAt)

structure Bounds (Γ : List (HF.Formula n)) (E : Site n) (L : Fin n) : Prop where
  eqs : Order.EqEnv Γ
  pair : Order.pairLaw n ∈ Γ
  closed : Pf Γ (pairClosure L) (2^234)
  carrier : Pf Γ (sub E.carrier L) (2^234)
  order : Pf Γ (sub E.order L) (2^234)
  names : Pf Γ (sub E.names L) (2^234)

theorem Bounds.map (a : Bounds Γ E L) (i : Force.extend f Γ Δ) :
    Bounds Δ (E.map f) (f L) :=
  ⟨a.eqs.map i,Decide.Graph.carryPair i a.pair,carry i a.closed,
    carry i a.carrier,carry i a.order,carry i a.names⟩

theorem close (h : Pf Γ (pairClosure L) (2^234)) (o : Pf Γ (op x y w) 0)
    (l : Pf Γ (.mem x L) (2^234+8)) (r : Pf Γ (.mem y L) (2^234+8)) :
    Pf Γ (.mem w L) (2^234+10) := by
  have a : Hit Γ (pairClosure L) (2^234) := ⟨h,of_decide_eq_true rfl⟩
  have b : Hit Γ ((op x y w).imp ((HF.Formula.mem x L).imp
      ((HF.Formula.mem y L).imp (.mem w L)))) (2^234+6) :=
    ((a.atSlot x).atSlot y).atSlot w
  exact (((b.ap o).ap l).ap r).pf

private theorem bound (a : Pf Γ (sub X L) (2^234)) (i : Pf Γ (.mem x X) 0) :
    Pf Γ (.mem x L) (2^234+8) := by
  have t : Hit Γ (sub X L) (2^234) := ⟨a,of_decide_eq_true rfl⟩
  exact pad ((t.atSlot x).ap i).pf (by decide)

private theorem triple (h : Bounds Γ E L) (px : Pf Γ (op p x u) 0)
    (uy : Pf Γ (op u y w) 0) (vp : Pf Γ (.mem p E.carrier) 0)
    (vx : Pf Γ (.mem x E.names) 0) (vy : Pf Γ (.mem y E.names) 0) :
    Pf Γ (.mem w L) (2^234+12) := by
  have l := close h.closed px (bound h.carrier vp) (bound h.names vx)
  have r := bound h.names vy
  have a : Hit Γ (pairClosure L) (2^234) := ⟨h.closed,of_decide_eq_true rfl⟩
  have b : Hit Γ ((op u y w).imp ((HF.Formula.mem u L).imp
      ((HF.Formula.mem y L).imp (.mem w L)))) (2^234+6) :=
    ((a.atSlot u).atSlot y).atSlot w
  exact (((b.ap uy).ap l).ap r).pf

private theorem insert (a : Bounds Γ E L) (h : Rows Γ φ E.carrier E.order L X)
    (vp : Pf Γ (.mem p E.carrier) 0) (vx : Pf Γ (.mem x E.names) 0)
    (vy : Pf Γ (.mem y E.names) 0) (t : Pf Γ (lookup φ E.carrier E.order p x y) 0) :
    Pf Γ (hasF X p x y) (2^234+1000) := by
  refine pad (openAt (Q:=hasF X p x y) (e:=2^234+648)
    (Order.makePairs a.pair p x) (of_decide_eq_true rfl) (of_decide_eq_true rfl) ?_) (by decide)
  intro Δ i px
  refine openAt (Q:=hasF X.succ p.succ x.succ y.succ) (e:=2^234+600) (Order.makePairs (a.map i).pair 0 y.succ)
    (of_decide_eq_true rfl) (of_decide_eq_true rfl) ?_
  intro Θ j uy
  have k := comp i j
  have l := triple (p:=p.succ.succ) (x:=x.succ.succ) (y:=y.succ.succ) (u:=1) (w:=0)
    (a.map k) (carry j px) uy (carry k vp) (carry k vx) (carry k vy)
  have q := carry k t
  rw [renameLookup] at q
  have m := (h.map k).put (w:=0) (u:=1) (p:=p.succ.succ) (x:=x.succ.succ) (y:=y.succ.succ)
    (d:=0) l (carry j px) uy q
  change Pf Θ (hasF X.succ.succ p.succ.succ x.succ.succ y.succ.succ) _
  have g : Goal Θ (entry X.succ.succ 1 y.succ.succ) (2^234+560) := by
    refine Goal.witness (d:=2^234+548) 0 ?_
    exact (done uy).leftRight (done m)
  have z : Goal Θ (hasF X.succ.succ p.succ.succ x.succ.succ y.succ.succ) (2^234+596) := by
    refine Goal.witness (d:=2^234+584) 1 ?_
    exact (done (carry j px)).leftRight g
  exact z.raise (by decide) (of_decide_eq_true rfl)

private theorem iffTable (a : Bounds Γ E L) (h : Rows Γ φ E.carrier E.order L X)
    (vp : Pf Γ (.mem p E.carrier) 0) (vx : Pf Γ (.mem x E.names) 0)
    (vy : Pf Γ (.mem y E.names) 0) :
    Goal Γ (iffF (hasF X p x y) (lookup φ E.carrier E.order p x y)) (2^234+1040) := by
  have i := Force.addContext Γ (hasF X p x y)
  have j := Force.addContext Γ (lookup φ E.carrier E.order p x y)
  have l := (h.map i).read (p:=p) (x:=x) (y:=y) (a.map i).eqs (get List.mem_cons_self)
  have r := insert (p:=p) (x:=x) (y:=y) (a.map j) (h.map j) (carry j vp)
    (carry j vx) (carry j vy) (get List.mem_cons_self)
  exact ((done l).imp.leftRight (done r).imp).raise (by decide)

theorem Rows.spec (h : Rows Γ φ E.carrier E.order L X) (a : Bounds Γ E L) :
    Pf Γ (Signed.spec φ E X) (2^235) := by
  have s : depth (Signed.spec φ E X) ≤ 430 := by
    have z := h.small
    rw [Signed.spec,depth_rename,specF_depth]
    omega
  suffices g : Goal Γ (Signed.spec φ E X) (2^235) from g s
  let P := HF.Formula.mem 0 E.carrier.succ
  let Q := HF.Formula.mem 0 E.names.succ.succ
  let R := HF.Formula.mem 0 E.names.succ.succ.succ
  have i := Order.added P Γ
  have j := Order.added Q (P :: Γ.map (rename Fin.succ))
  have k := Order.added R (Q :: (P :: Γ.map (rename Fin.succ)).map (rename Fin.succ))
  have t := comp i (comp j k)
  have r := iffTable (p:=2) (x:=1) (y:=0) (a.map t) (h.map t)
    (get (.tail _ (.tail _ List.mem_cons_self))) (get (.tail _ List.mem_cons_self))
    (get List.mem_cons_self)
  simp only [Signed.spec,specF,Superhuge.both,Line.rename_and,rename,Line.rename_comp,mapFive]
  exact r.imp.all.imp.all.imp.all.raise (by decide)

end AtomicTable
end Q5Bounds.Frontend.SetProof.Search.Reflection.Operation.Forward.Joint.Lookup.Listing.Collection.Cross
end
