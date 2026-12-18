import Q5Bounds.Q5.Lower.Frontend.CodeSiteRankCollectionCross

/-! # Every name at the cut is a name at the final stage

The old domain itself is a clean family for the final carrier. A
singleton tag on one of its entries belongs to the old carrier by
cleanliness and hence to the final carrier by the order comparison.
-/
noncomputable section
namespace Q5Bounds.Frontend.SetProof.Search.Reflection.Operation.Forward.Joint.Lookup.Listing.Collection
open Q5Bounds.Q5.Lower
open LaverWA0 VonNeumannArithmetic
open CodeInduction CodeInduction.ForcedFinish
open SetArithmetic (rename two)
open GraphKit (depth)
open Order.Compose (done Hit Goal ordOfReg memOfIn inOfMem)
open Order.Compose.Joint.Ordinals (crossValid)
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

namespace Cross

private theorem labelUp (e : Force.extend α (expanded (target (site Ω))) Γ)
    (a : Domain Γ α W M L S)
    (nx : Pf Γ (.mem x S) 0) (r : Pf Γ (entry x y z) 0) :
    Pf Γ (Live.label (α 14) z) (3*T+200) := by
  let P := doubleton 0 0 z.succ
  have i := Order.added P Γ
  have a' := a.map i
  have e' := comp e i
  have y₀ := Order.Compose.Joint.Ordinals.tagValid
    (x:=x.succ) (u:=y.succ) (z:=z.succ) (y:=0) (oldHead e')
    (pad a'.namesAt (by decide)) (pad (carry i nx) (by decide))
    (pad (carry i r) (by decide)) (get List.mem_cons_self)
  let Q := HF.Formula.mem 0 (α 3).succ
  have j := Force.addContext (P :: Γ.map (rename Fin.succ)) Q
  have t := crossValid (x:=(α 13).succ) (y:=0) (oldHead (comp e' j))
    (validAt (comp e' j)) (get List.mem_cons_self)
  exact (t.inlineProof y₀).impI.allI.enlarge (of_decide_eq_true rfl) (by unfold T; omega)

private theorem cleanUp (e : Force.extend α (expanded (target (site Ω))) Γ)
    (a : Domain Γ α W M L S) :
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

theorem inside (a : Domain Γ α W M L S) (nx : Pf Γ (.mem x S) d) :
    Pf Γ (.mem x L) (max d T + 300) := by
  have h := (NameChild.atName a.namesAt x).left.ap nx
  exact pad (memOfIn a.data.low.layer.unif a.data.low.lev h.left.pf) (by unfold T; omega)

theorem live (e : Force.extend α (expanded (target (site Ω))) Γ)
    (a : Domain Γ α W M L S) (nx : Pf Γ (.mem x S) T) :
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

end Cross

end Q5Bounds.Frontend.SetProof.Search.Reflection.Operation.Forward.Joint.Lookup.Listing.Collection
end
