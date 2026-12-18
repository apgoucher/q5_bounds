import Q5Bounds.Q5.Lower.Frontend.CodeJointActivityRank

/-! # Projecting activity to a smaller condition

For each tag z keep the same row of A. Under the assumption that z
is nonempty, open its singleton description. The old label s is in L
by the rank lemma. Replace q ≤ s with r ≤ s and use the same witness
s. The comparison assumption is the only use of the order of labels.
-/
noncomputable section
namespace Q5Bounds.Frontend.SetProof.Search.Reflection.Operation.Forward.Joint.Activity
open Q5Bounds.Q5.Lower
open LaverWA0 VonNeumannArithmetic
open CodeInduction
open SetArithmetic (rename two three)
open GraphKit (depth depth_and depth_rename depth_ex)
open GraphKit.Orders (inLevelF dep_in)
open Force (Pf Site K get pad ap carry comp carryValid)
open Order.Compose
open Decide
open Q5Bounds.Choice.SetForcing
variable {n m d : Nat} {Γ : List (HF.Formula n)} {Δ : List (HF.Formula m)}
    {f : Fin n → Fin m} {w : Site n} {A j q r z t c L s : Fin n}
attribute [local irreducible] Force.tr Atoms.EqLogic.active

open Force (edge N)

def Compare (Γ : List (HF.Formula n)) (w : Site n) (L q r : Fin n) : Prop :=
  ∀ {m} {Δ : List (HF.Formula m)} {f : Fin n → Fin m}, Force.extend f Γ Δ →
    ∀ s, Pf Δ (Force.valid (w.map f) s) 512 → Pf Δ (.mem s (f L)) 512 →
      Pf Δ (edge (w.map f) (f q) s) 512 → Pf Δ (edge (w.map f) (f r) s) (2^239)

theorem Compare.map (a : Compare Γ w L q r) (i : Force.extend f Γ Δ) :
    Compare Δ (w.map f) (f L) (f q) (f r) := fun j => a (comp i j)

private theorem single (a : CheckRank.Frame Γ c L) (h : Compare Γ w L q r)
    (v : Pf Γ (Force.valid w r) 512) (l : Pf Γ (.mem z L) (2^103))
    (u : Pf Γ (Filter.condition w q z) 25) :
    Pf Γ (Filter.condition w r z) (2^239+2^104+132) := by
  let P := andF (doubleton 0 0 z.succ) (andF (.mem 0 w.carrier.succ)
    (Certificate.belowF q.succ 0 w.carrier.succ w.order.succ))
  let Λ := P :: Γ.map (rename Fin.succ)
  let S := HF.Formula.mem 0 L.succ
  have i := Order.added P Γ
  have j := Force.addContext Λ S
  have b : Hit Γ (ex P) 25 := ⟨u,of_decide_eq_true rfl⟩
  have low := labelMember (a.map i) (carry i l) b.opened.left.pf
  have e := b.opened.right.left.pf
  have f := b.opened.right.right.right.pf
  have m := h (comp i j) 0 (pad (Order.extra S e) (by decide))
    (get List.mem_cons_self) (pad (Order.extra S f) (by decide))
  have p := m.inlineProof low
  have t := (carryValid i v).andI p (of_decide_eq_true rfl)
  have y := b.opened.left.pf.andI (e.andI t (of_decide_eq_true rfl)) (of_decide_eq_true rfl)
  have k : Pf Λ (Filter.condition (w.map Fin.succ) r.succ z.succ)
      (2^104+2^239+84) := by
    unfold Filter.condition
    exact Deriv.exI 0 y (of_decide_eq_true rfl)
  exact b.elim (p:=Filter.condition w r z) (done k) (of_decide_eq_true rfl)

private theorem replace (a : CheckRank.Frame Γ c L) (h : Compare Γ w L q r)
    (v : Pf Γ (Force.valid w r) 512) (l : Pf Γ (.mem z L) (2^103))
    (u : Pf Γ (Filter.mark w q z) 24) :
    Pf Γ (Filter.mark w r z) (2^239+2^104+134) := by
  let U := N (empty z)
  have i := Force.addContext Γ U
  have t : Pf (U :: Γ) (Filter.condition w q z) 25 :=
    ap (Order.extra U u) (get (d:=0) List.mem_cons_self)
  have e := single (a.map i) (h.map i) (Order.extra U v) (Order.extra U l) t
  exact e.impI.enlarge (of_decide_eq_true rfl) le_rfl

theorem project (a : CheckRank.Frame Γ c L) (h : Compare Γ w L q r)
    (v : Pf Γ (Force.valid w r) 512) (l : Pf Γ (.mem A L) 512)
    (u : Pf Γ (Atoms.EqLogic.active w q t A) 512) :
    Pf Γ (Atoms.EqLogic.active w r t A) (2^240) := by
  let P := andF (entry A.succ t.succ 0) (Filter.mark (w.map Fin.succ) q.succ 0)
  let Q := andF (entry A.succ t.succ 0) (Filter.mark (w.map Fin.succ) r.succ 0)
  unfold Atoms.EqLogic.active at u ⊢
  have b : Hit Γ (ex P) 512 := ⟨u,of_decide_eq_true rfl⟩
  have i := Order.added P Γ
  have e := b.opened.left.pf
  have k := label (a.map i) (carry i l) e
  have m := replace (a.map i) (h.map i) (carryValid i v) k b.opened.right.pf
  have z := e.andI m (of_decide_eq_true rfl)
  have w := z.exFresh (of_decide_eq_true rfl)
  exact pad (b.elim (p:=ex Q) (done w) (of_decide_eq_true rfl)) (by decide)

end Q5Bounds.Frontend.SetProof.Search.Reflection.Operation.Forward.Joint.Activity
end
