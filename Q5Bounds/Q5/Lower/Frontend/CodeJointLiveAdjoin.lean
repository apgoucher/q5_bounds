import Q5Bounds.Q5.Lower.Frontend.CodeJointLiveRows
import Q5Bounds.Q5.Lower.Frontend.CodeCheckAdjoin

/-! # The hereditary clauses for the tagged adjunction

Open the ordered pair in an entry of A. Its membership is inherited
from g or it equals the displayed pair. In the first case rebuild the
entry in g, in the second compare the coordinates and use emptiness
of the new label.
-/
noncomputable section
namespace Q5Bounds.Frontend.SetProof.Search.Reflection.Operation.Forward.Joint.Live
open Q5Bounds.Q5.Lower
open LaverWA0 VonNeumannArithmetic
open CodeInduction
open SetArithmetic (rename two three)
open GraphKit (depth depth_and depth_ex depth_rename)
open GraphKit.Orders (carrierF inLevelF)
open Force (Pf K Site named pad get ap carry comp)
open Order.Compose (Hit Goal done)
open Decide
variable {n m d l : Nat} {Γ : List (HF.Formula n)} {Δ : List (HF.Formula m)}
  {f : Fin n → Fin m} {w : Site n} {W κ L b M g p c t A S C y z u v x r : Fin n}

open private Family.compareAtPair from Q5Bounds.Q5.Lower.Frontend.CodeFamilyCleanTag

private theorem oldPair (a : FamilySite.Data Γ w W κ L b M) (lg : Pf Γ (named w g) 512)
    (o : Pf Γ (VonNeumannArithmetic.ordered y r u) 24) (m : Pf Γ (.mem u g) 0) :
    Pf Γ (Family.entryClauses w.carrier w.names y r) (2^100+4184) := by
  let P := entry g y r
  have i := Force.addContext Γ P
  have j := oldRow (x:=g) (y:=y) (c:=r) (a.map i) (Order.extra P lg)
    (get List.mem_cons_self)
  exact j.inlineProof (Graph.entryIntro o m)

theorem newPair (E : Order.EqEnv Γ) (lp : Pf Γ (named w p) 512)
    (e : Pf Γ (empty c) 0) (o : Pf Γ (VonNeumannArithmetic.ordered p c t) 0)
    (q : Pf Γ (VonNeumannArithmetic.ordered y r u) 24) (h : Pf Γ (.eq u t) 0) :
    Pf Γ (Family.entryClauses w.carrier w.names y r) 1584 := by
  let P := named w p
  let Q := VonNeumannArithmetic.ordered y r t
  have j : Pf (Q :: P :: Γ) (Family.entryClauses w.carrier w.names y r) 672 :=
    Family.compareAtPair (u:=p) (a:=c) (t:=t) (y:=y) (c:=r)
      ((E.push P).push Q) w.carrier (get (.tail _ List.mem_cons_self))
      (pad (Order.extra Q (Order.extra P e)) (by decide))
      (pad (Order.extra Q (Order.extra P o)) (by decide)) (get List.mem_cons_self)
  exact (j.inlineProof (Order.extra P (Graph.changePair E q h))).inlineProof lp

private theorem onePair (a : FamilySite.Data Γ w W κ L b M)
    (lg : Pf Γ (named w g) 512) (lp : Pf Γ (named w p) 512)
    (e : Pf Γ (empty c) 0) (o : Pf Γ (VonNeumannArithmetic.ordered p c t) 0)
    (aj : Pf Γ (Graph.adjoin g t A) 0) (q : Pf Γ (VonNeumannArithmetic.ordered y r u) 24)
    (m : Pf Γ (.mem u A) 24) :
    Pf Γ (Family.entryClauses w.carrier w.names y r) (2^100+4204) := by
  let i := Force.addContext Γ (.mem u g)
  let j := Force.addContext Γ (.eq u t)
  have l := oldPair (g:=g) (u:=u) (a.map i) (carry i lg)
    (y:=y) (r:=r) (carry i q) (get List.mem_cons_self)
  have h := newPair (a.high.ground.equality.map j) (Order.extra _ lp) (Order.extra _ e)
    (Order.extra _ o) (Order.extra _ q) (get List.mem_cons_self)
  exact Graph.casesOr ((Graph.atAdjoin aj u).left.ap m) (of_decide_eq_true rfl) l h

theorem adjoinRows (a : FamilySite.Data Γ w W κ L b M)
    (lg : Pf Γ (named w g) 512) (lp : Pf Γ (named w p) 512)
    (e : Pf Γ (empty c) 0) (o : Pf Γ (VonNeumannArithmetic.ordered p c t) 0)
    (aj : Pf Γ (Graph.adjoin g t A) 0) : Rows Γ w A := by
  intro m Δ f i y r h
  let P := andF (VonNeumannArithmetic.ordered y.succ r.succ 0) (.mem 0 (f A).succ)
  have q := Hit.mk h ((Graph.entDepth ..).trans (by decide))
  have j := Order.added P Δ
  have k := comp i j
  have yes := onePair (g:=(Fin.succ ∘ f) g) (p:=(Fin.succ ∘ f) p) (c:=(Fin.succ ∘ f) c) (t:=(Fin.succ ∘ f) t)
    (u:=0) (y:=y.succ) (r:=r.succ) (a.map k) (carry k lg) (carry k lp)
    (carry k e) (carry k o) (Graph.mapAdjoin (f:=Fin.succ ∘ f) k aj) q.opened.left.pf q.opened.right.pf
  exact pad (q.elim (e:=2^100+4204) (done yes) (of_decide_eq_true rfl)) (by decide)

end Q5Bounds.Frontend.SetProof.Search.Reflection.Operation.Forward.Joint.Live
end
