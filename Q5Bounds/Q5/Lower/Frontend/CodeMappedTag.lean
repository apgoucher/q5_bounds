import Q5Bounds.Q5.Lower.Frontend.CodeMappedPair
import Q5Bounds.Q5.Lower.Frontend.CodeJointGraphDomain
import Q5Bounds.Q5.Lower.Frontend.CodeJointSymmetryUse

/-! # Empty and singleton labels of an active entry -/
noncomputable section
namespace Q5Bounds.Frontend.SetProof.Greatest.Permutation.Mapped
open Q5Bounds.Q5.Lower
open LaverWA0 VonNeumannArithmetic
open CodeInduction
open Force (Pf K get ap pad carry comp N)
open SetArithmetic (rename two three)
open GraphKit (depth depth_and depth_ex depth_rename)
open Order.Compose (Hit Goal done)
open private Line.rename_and Line.rename_ex Line.rename_comp
  from Q5Bounds.Q5.Lower.Frontend.CodeLineTheory
open Q5Bounds.Frontend.SetProof.Order (EqEnv extra)
variable {n m d e : Nat} {Γ : List (HF.Formula n)} {Δ : List (HF.Formula m)}
    {f : Fin n → Fin m} {G F M x y z v w u a b p q t c : Fin n}
    {P Q R : HF.Formula n}

open Search.Reflection.Operation.Forward.Joint.Symmetry.Image
open private Search.Reflection.Operation.Forward.Joint.Symmetry.Image.fourAt
  from Q5Bounds.Q5.Lower.Frontend.CodeJointSymmetryUse
open Q5Bounds.Choice.SetForcing.Certificate (belowF)
variable {A : Force.Site n} {s : Fin n}

def witness (A : Force.Site n) (p c u : Fin n) :=
  andF (doubleton u u c) (andF (Force.valid A u) (belowF p u A.carrier A.order))

def tag (A : Force.Site n) (p c : Fin n) :=
  orF (empty c) (ex (witness (A.map Fin.succ) p.succ c.succ 0))

private theorem emptyLabel (E : EqEnv Γ) (l : Pf Γ (label F c b) 72)
    (emp : Pf Γ (empty c) 0) : Pf Γ (empty b) 14000 := by
  have a : Pf Γ (N (taggedAt F c b)) 1200 := by
    let P := taggedAt F c b
    have k := seenTag (T:=F) (x:=c) (y:=b) (Γ:=P :: Γ) (get List.mem_cons_self)
    have no : Pf (P :: Γ) .bot 1072 := by
      refine openAt k (of_decide_eq_true rfl) (of_decide_eq_true rfl) (e:=81) ?_
      intro Θ i j
      have g : Pf Θ (empty c.succ) 0 := carry i (extra P emp)
      have z := (Hit.mk g (of_decide_eq_true rfl)).atSlot 0
      exact (z.ap ((E.map (comp (plusHyp Γ P) i)).leftMem (pad j (by decide)))).pf
    exact no.impI.enlarge (of_decide_eq_true rfl) (by decide)
  have eq := (ap l a).left (of_decide_eq_true rfl)
  exact pad (changeFirst E (empty (0:Fin 1)) (by decide) Fin.elim0 eq emp) (by decide)

structure Step (Γ : List (HF.Formula n)) (A : Force.Site n) (F p q : Fin n) : Prop where
  eq : EqEnv Γ
  valid : Keeps Γ F A.carrier
  ord : Pf Γ (preservesOrder A F) (34*Force.T)
  pair : Pf Γ (entry F p q) 0
  left : Pf Γ (Force.valid A p) 0
  right : Pf Γ (Force.valid A q) 0

theorem Step.map (a : Step Γ A F p q) (i : Force.extend f Γ Δ) :
    Step Δ (A.map f) (f F) (f p) (f q) :=
  ⟨a.eq.map i,fun j => a.valid (comp i j),carry i a.ord,carry i a.pair,
    Force.carryValid i a.left,Force.carryValid i a.right⟩

private theorem Step.live (a : Step Γ A F p q)
    (m : Pf Γ (entry F u t) 14000) (v : Pf Γ (Force.valid A u) 48) :
    Pf Γ (Force.valid A t) (34*Force.T+6) := by
  let B := entry F u t
  let C := Force.valid A u
  have i := comp (plusHyp Γ B) (plusHyp (B::Γ) C)
  have l := a.valid i u t (get (.tail _ List.mem_cons_self)) (get List.mem_cons_self)
  exact cite m (of_decide_eq_true rfl) (of_decide_eq_true rfl)
    (cite (extra _ v) (of_decide_eq_true rfl) (of_decide_eq_true rfl) l)

private theorem Step.singleton {j : Fin n} (a : Step Γ A F p q)
    (h : Pf Γ (witness A p c u) 0) (k : Pf Γ (tagged F c b j t) 0) :
    Pf Γ (ex (witness (A.map Fin.succ) q.succ b.succ 0)) (34*Force.T+120) := by
  have l := Hit.mk h (of_decide_eq_true rfl)
  have r := Hit.mk k (of_decide_eq_true rfl)
  have eq := Order.singletonOut (pad l.left.pf (by decide)) (a.eq.leftMem (pad r.left.pf (by decide)))
  have m := entryChange a.eq (T:=F) (y:=t) eq (pad r.right.right.pf (by decide))
  have v := a.live (pad m (by decide)) l.right.left.pf
  have o := Search.Reflection.Operation.Forward.Joint.Symmetry.Image.fourAt (Hit.mk a.ord (of_decide_eq_true rfl)) p q u t
  have e : Pf Γ (Force.edge A q t) (34*Force.T+13) :=
    (((((o.ap a.pair).ap m).ap a.left).ap a.right).ap l.right.right.right.pf).pf
  have goal : Goal Γ (ex (witness (A.map Fin.succ) q.succ b.succ 0)) (34*Force.T+120) := by
    refine Goal.raise (d:=34*Force.T+85+12) ?_ (by decide)
    apply Goal.witness t
    exact (done r.right.left.pf).leftRight ((done v).leftRight
      ((done a.right).leftRight (done e)))
  exact goal (of_decide_eq_true rfl)

private theorem Step.fromWitness (a : Step Γ A F p q)
    (l : Pf Γ (label F c b) 72) (r : Pf Γ (witness A p c u) 0) :
    Pf Γ (ex (witness (A.map Fin.succ) q.succ b.succ 0)) (34*Force.T+216) := by
  have s : Pf Γ (ex (doubleton 0 0 c.succ)) 36 :=
    Deriv.exI u (r.left (of_decide_eq_true rfl)) (of_decide_eq_true rfl)
  have pos := mustMatch (P:=taggedAt F c b) (Q:=.eq c b) l s
    (of_decide_eq_true rfl) (of_decide_eq_true rfl) (of_decide_eq_true rfl)
  refine openPair pos (of_decide_eq_true rfl) (of_decide_eq_true rfl)
    (e:=34*Force.T+120) ?_
  intro Θ i h
  exact (a.map i).singleton (c:=c.succ.succ) (b:=b.succ.succ) (u:=u.succ.succ) (j:=1) (t:=0)
    (carry i r) h

theorem Step.transport (a : Step Γ A F p q)
    (l : Pf Γ (label F c b) 72) (r : Pf Γ (tag A p c) 24) :
    Pf Γ (tag A q b) (34*Force.T+266) := by
  let Y := N (empty b)
  let Δ := Y :: Γ
  have i := plusHyp Γ Y
  have ne : Pf Δ (N (empty c)) 14003 := by
    have em := emptyLabel (F:=F) (c:=c) (b:=b) (a.eq.map (comp i (plusHyp Δ (empty c))))
      (extra _ (extra Y l)) (get List.mem_cons_self)
    exact (ap (get (d:=0) (.tail _ List.mem_cons_self)) em).impI.enlarge
      (of_decide_eq_true rfl) le_rfl
  have u := ap (extra Y r) ne
  have goal : Goal Γ (tag A q b) (34*Force.T+266) := by
    apply Goal.imp
    apply done
    -- introduce the concrete condition stored at the source label
    refine openAt u (of_decide_eq_true rfl) (of_decide_eq_true rfl) (e:=34*Force.T+216) ?_
    intro Θ j k
    exact (a.map (comp i j)).fromWitness (b:=b.succ) (c:=c.succ) (u:=0)
      (carry (comp i j) l) k
  exact goal (of_decide_eq_true rfl)
end Q5Bounds.Frontend.SetProof.Greatest.Permutation.Mapped
end
