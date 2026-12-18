import Q5Bounds.Q5.Lower.Frontend.CodeCheckAdjoin
import Q5Bounds.Q5.Lower.Frontend.CodeCheckRealiseTag
import Q5Bounds.Q5.Lower.Frontend.CodeSetSupply
import Q5Bounds.Q5.Lower.Frontend.CodeDecideGround

/-! # Active children of a name extended by one empty-tag row -/
noncomputable section
namespace Q5Bounds.Frontend.SetProof.Search.Reflection.Operation.Forward.Joint
open Q5Bounds.Q5.Lower
open LaverWA0 VonNeumannArithmetic
open Q5Bounds.Choice.SetForcing
open SetArithmetic (rename two three)
open GraphKit (depth depth_rename depth_and depth_ex)
open Atoms.EqLogic (memAt eqAt carryActive carryEq)
open Force Decide
variable {n m d : Nat} {Γ : List (HF.Formula n)} {Δ : List (HF.Formula m)}
    {w : Site n} {g p c t A q x z b r s : Fin n} {f : Fin n → Fin m}
open Order.Compose (Hit Goal done)
open private Decide.Graph.activatePair from Q5Bounds.Q5.Lower.Frontend.CodeCheckRealiseTag
open private Decide.Graph.sameWitness from Q5Bounds.Q5.Lower.Frontend.CodeCheckAdjoinMono

structure InsertRows (Γ : List (HF.Formula n)) (g p c t A : Fin n) : Prop where
  eq : Order.EqEnv Γ
  zero : Pf Γ (empty c) 0
  pair : Pf Γ (VonNeumannArithmetic.ordered p c t) 0
  adjoin : Pf Γ (Graph.adjoin g t A) 0

namespace InsertRows

theorem map (a : InsertRows Γ g p c t A) (i : Force.extend f Γ Δ) :
    InsertRows Δ (f g) (f p) (f c) (f t) (f A) := by
  have h := carry i a.pair
  rw [Graph.orderedEq] at h
  exact ⟨a.eq.map i,carry i a.zero,h,Graph.mapAdjoin i a.adjoin⟩

theorem own (a : InsertRows Γ g p c t A) (w : Site n) (q : Fin n) :
    Pf Γ (child w q p A) H :=
  pad (Decide.Graph.activatePair w q a.zero a.pair (Graph.newMember a.eq a.adjoin)) (by decide)

theorem incl (a : InsertRows Γ g p c t A) (old : Pf Γ (child w q x g) 512) :
    Pf Γ (child w q x A) H := by
  have k := Hit.mk old ((Atoms.EqLogic.activeDepth ..).trans (by decide))
  have h : Goal Γ (child w q x A) (max 512 (153+24+12)+48) := by
    apply Decide.Graph.sameWitness (e:=153+24) k
    intro Λ i l
    have v := Graph.entryMono (Graph.carrySub i (Graph.subsetOfAdjoin a.adjoin)) l.left.pf
    exact (done v).leftRight (done l.right.pf)
  exact pad (h ((Atoms.EqLogic.activeDepth ..).trans (by decide))) (by decide)

private theorem comparePair (a : InsertRows Γ g p c t A) (o : Pf Γ (VonNeumannArithmetic.ordered x z b) 24)
    (e : Pf Γ (.eq b t) 0) : Pf Γ (.eq x p) 896 := by
  have h := Graph.changePair a.eq o e
  have l := (a.eq.push (VonNeumannArithmetic.ordered x z t)).push (VonNeumannArithmetic.ordered p c t)
  have k := (l.injective (x:=x) (y:=z) (u:=p) (v:=c) (w:=t)
    (.tail _ List.mem_cons_self) List.mem_cons_self).1
  exact (k.inlineProof (Order.extra _ a.pair)).inlineProof h

/-- An entry outside the old name has the first coordinate of the added row. -/
private theorem lastEntry (a : InsertRows Γ g p c t A)
    (e : Pf Γ (entry A x z) 24) (no : Pf Γ (N (entry g x z)) 0) :
    Pf Γ (.eq x p) 1100 := by
  let P := andF (VonNeumannArithmetic.ordered x.succ z.succ 0) (.mem 0 A.succ)
  let Λ := P :: Γ.map (rename Fin.succ)
  have i := Order.added P Γ
  have k := Hit.mk e ((Graph.entDepth ..).trans (by decide))
  have o : Pf Λ (VonNeumannArithmetic.ordered x.succ z.succ 0) 24 := k.opened.left.pf
  have h : Pf Λ (N (entry g.succ x.succ z.succ)) 0 := carry i no
  have n : Pf Λ (N (.mem 0 g.succ)) 64 := by
    let B := HF.Formula.mem 0 g.succ
    have u := Graph.entryIntro (Order.extra B o) (get (d:=0) List.mem_cons_self)
    exact (ap (Order.extra B h) u).impI.enlarge (of_decide_eq_true rfl) (by decide)
  have j := a.map i
  have l := (Graph.atAdjoin j.adjoin 0).left.ap k.opened.right.pf
  have same := ap l.pf n
  let Q := HF.Formula.eq 0 t.succ
  have v := (j.map (addContext Λ Q)).comparePair (Order.extra Q o) (get List.mem_cons_self)
  exact pad (k.elim (p:=.eq x p) (done (v.inlineProof same)) (of_decide_eq_true rfl)) (by decide)

private def mark (w : Site n) (q z : Fin n) :=
  orF (empty z) (ex (andF (doubleton 0 0 z.succ) (andF (.mem 0 w.carrier.succ)
    (Certificate.belowF q.succ 0 w.carrier.succ w.order.succ))))

private theorem lastChild (a : InsertRows Γ g p c t A)
    (act : Pf Γ (child w q x A) 512) (no : Pf Γ (N (child w q x g)) 0) :
    Pf Γ (.eq x p) 1300 := by
  let P := andF (entry A.succ x.succ 0) (mark (w.map Fin.succ) q.succ 0)
  let Λ := P :: Γ.map (rename Fin.succ)
  let B := entry g.succ x.succ 0
  have i := Order.added P Γ
  have k : Hit Γ (ex P) 512 := ⟨act,(Atoms.EqLogic.activeDepth ..).trans (by decide)⟩
  have n : Pf Λ (N B) 70 := by
    have h : Pf (B :: Λ) B 0 := get List.mem_cons_self
    have v := h.andI (Order.extra B k.opened.right.pf) (of_decide_eq_true rfl)
    have u := v.exFresh (of_decide_eq_true rfl)
    have f := Order.extra B (carry i no)
    exact (ap f u).impI.enlarge (of_decide_eq_true rfl) (by decide)
  have h := ((a.map i).map (addContext Λ (N B))).lastEntry
    (Order.extra (N B) k.opened.left.pf) (get List.mem_cons_self)
  exact pad (k.elim (p:=.eq x p) (done (h.inlineProof n)) (of_decide_eq_true rfl)) (by decide)

/-- The old-child alternative is a ground statement. In the remaining case
the equality of coordinates gives forced equality at the valid condition. -/
theorem split (a : InsertRows Γ g p c t A) (D : Foundation.Data Γ w)
    (v : Pf Γ (Force.valid w q) 512) (act : Pf Γ (child w q x A) 512) :
    Pf Γ (orF (child w q x g) (eqAt w q x p)) H := by
  have i := addContext Γ (N (child w q x g))
  have h := (a.map i).lastChild (carryActive i act) (get List.mem_cons_self)
  have e : Pf (N (child w q x g) :: Γ) (eqAt w q x p) (J+8000) :=
    toForced (a.eq.map i) (D.map i) (carryValid i v) (pad h (by decide))
  apply e.impI.enlarge _ (by decide)
  have r := Atoms.EqLogic.activeDepth w q x g
  have s := Atoms.EqLogic.eqDepth w q x p
  simp only [child,price,depth,K]; omega

end InsertRows

end Q5Bounds.Frontend.SetProof.Search.Reflection.Operation.Forward.Joint
end
