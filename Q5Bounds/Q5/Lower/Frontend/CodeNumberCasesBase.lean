import Q5Bounds.Q5.Lower.Frontend.CodeDecideGround

/-! # Removing a set and every set containing it from an inductive set -/
noncomputable section
namespace Q5Bounds.Frontend.SetProof.Decide
open Q5Bounds.Q5.Lower
open LaverWA0 VonNeumannArithmetic
open CodeInduction
open Q5Bounds.Choice.SetForcing
open Superhuge.GroundTransfer
open SetArithmetic (rename two three)
open GraphKit (depth depth_rename depth_and depth_ex)
open Force

variable {n m d e : Nat} {Γ : List (HF.Formula n)} {Δ : List (HF.Formula m)}
    {s x a b z X Y : Fin n} {f : Fin n → Fin m}

namespace NumberCases

def avoid (s z : Fin n) := andF (N (.eq z s)) (N (.mem s z))
def keep (X s z : Fin n) := andF (.mem z X) (avoid s z)
def point (X s Y z : Fin n) :=
  andF ((HF.Formula.mem z Y).imp (keep X s z)) ((keep X s z).imp (.mem z Y))
def cutSet (X s Y : Fin n) := HF.Formula.all (point X.succ s.succ Y.succ 0)

def Separate (Γ : List (HF.Formula n)) : Prop :=
  ∀ {m : Nat} {Δ : List (HF.Formula m)} {f : Fin n → Fin m}, Force.extend f Γ Δ →
    ∀ X s : Fin m, Pf Δ (ex (cutSet X.succ s.succ 0)) 10

def baseAt (X : Fin n) := ex (andF (empty 0) (.mem 0 X.succ))
def nextAt (X x : Fin n) := ex (andF (successor x.succ 0) (.mem 0 X.succ))
def closedAt (X : Fin n) := HF.Formula.all (.imp (.mem 0 X.succ) (nextAt X.succ 0))
def induct (X : Fin n) := andF (baseAt X) (closedAt X)
def seed : HF.Formula n := ex (induct 0)

def prior (a : Fin n) := ex (andF (.mem 0 a.succ) (successor 0 a.succ))
def previous (a : Fin n) := ex (andF (.mem 0 a.succ) (andF (number 0) (successor 0 a.succ)))
def casesAt (a : Fin n) := orF (empty a) (previous a)

structure Exclude (Γ : List (HF.Formula n)) (X s : Fin n) : Prop where
  zero {m : Nat} {Δ : List (HF.Formula m)} {f : Fin n → Fin m} :
    Force.extend f Γ Δ → ∀ z, Pf Δ (empty z) 24 → Pf Δ (.mem z (f X)) 24 →
      Pf Δ (N (.eq z (f s))) 602
  step {m : Nat} {Δ : List (HF.Formula m)} {f : Fin n → Fin m} :
    Force.extend f Γ Δ → ∀ x z, Pf Δ (successor x z) 24 → Pf Δ (.mem z (f X)) 24 →
      Pf Δ (N (.eq z (f s))) 602

theorem Exclude.map (h : Exclude Γ X s) (i : Force.extend f Γ Δ) :
    Exclude Δ (f X) (f s) where
  zero j := h.zero (comp i j)
  step j := h.step (comp i j)

theorem atPoint (c : Pf Γ (cutSet X s Y) 0) (z : Fin n) :
    Pf Γ (point X s Y z) 2 :=
  (c.allE z).enlarge (max_le le_rfl (of_decide_eq_true rfl)) le_rfl

private theorem includeAt (c : Pf Γ (cutSet X s Y) 0)
    (m : Pf Γ (.mem z X) 24) (neq : Pf Γ (N (.eq z s)) 602) (no : Pf Γ (N (.mem s z)) 84) :
    Pf Γ (.mem z Y) 651 :=
  ap ((atPoint c z).right (of_decide_eq_true rfl))
    (m.andI (neq.andI no (of_decide_eq_true rfl)) (of_decide_eq_true rfl))

private theorem keepEmpty (h : Exclude Γ X s) (c : Pf Γ (cutSet X s Y) 0)
    (u : Pf Γ (baseAt X) 24) : Pf Γ (baseAt Y) 735 := by
  let P := andF (empty 0) (HF.Formula.mem 0 X.succ)
  have i := Atoms.Mem.bind (Γ:=Γ) (a:=P)
  have t : Pf (P :: Γ.map (rename Fin.succ)) P 0 := get List.mem_cons_self
  have e := t.left (of_decide_eq_true rfl)
  have m := t.right (of_decide_eq_true rfl)
  have l := h.zero i 0 e m
  have r : Pf (P :: Γ.map (rename Fin.succ)) (N (.mem s.succ 0)) 84 :=
    (e.allE s.succ).enlarge (max_le le_rfl (of_decide_eq_true rfl)) (by decide)
  have c' : Pf (P :: Γ.map (rename Fin.succ)) (cutSet X.succ s.succ Y.succ) 0 := carry i c
  have k := e.andI (includeAt c' m l r) (of_decide_eq_true rfl)
  exact u.exE (k.exFresh (of_decide_eq_true rfl)) (of_decide_eq_true rfl)
    (of_decide_eq_true rfl)

private theorem lacks (E : Order.EqEnv Γ) (q : Pf Γ (avoid s x) 51)
    (u : Pf Γ (successor x z) 24) : Pf Γ (N (.mem s z)) 84 := by
  have g : Pf Γ (andF ((HF.Formula.mem s z).imp (orF (.mem s x) (.eq s x)))
      ((orF (.mem s x) (.eq s x)).imp (.mem s z))) 26 :=
    (u.allE s).enlarge (max_le le_rfl (of_decide_eq_true rfl)) le_rfl
  let p := HF.Formula.mem s z
  have l := Order.extra p (g.left (of_decide_eq_true rfl))
  have k := ap l (get (d:=0) List.mem_cons_self)
  have sx := ap k (Order.extra p (q.right (of_decide_eq_true rfl)))
  have bad := ap (Order.extra p (q.left (of_decide_eq_true rfl))) ((E.push p).symm sx)
  exact bad.impI.enlarge (max_le le_rfl (of_decide_eq_true rfl)) le_rfl

private theorem keepStep (E : Order.EqEnv Γ) (h : Exclude Γ X s)
    (c : Pf Γ (cutSet X s Y) 0) (u : Pf Γ (closedAt X) 24)
    (m : Pf Γ (.mem x Y) 0) : Pf Γ (nextAt Y x) 735 := by
  have k := ap ((atPoint c x).left (of_decide_eq_true rfl)) m
  have r : Pf Γ ((HF.Formula.mem x X).imp (nextAt X x)) 26 :=
    (u.allE x).enlarge (max_le le_rfl (of_decide_eq_true rfl)) le_rfl
  have old := ap r (k.left (of_decide_eq_true rfl))
  let P := andF (successor x.succ 0) (HF.Formula.mem 0 X.succ)
  let D := P :: Γ.map (rename Fin.succ)
  have i := Atoms.Mem.bind (Γ:=Γ) (a:=P)
  have b : Pf D P 0 := get List.mem_cons_self
  have a := b.left (of_decide_eq_true rfl)
  have v := b.right (of_decide_eq_true rfl)
  have neq := h.step i x.succ 0 a v
  have q : Pf D (avoid s.succ x.succ) 51 := carry i (k.right (of_decide_eq_true rfl))
  have c' : Pf D (cutSet X.succ s.succ Y.succ) 0 := carry i c
  have z := a.andI (includeAt c' v neq (lacks (E.map i) q a)) (of_decide_eq_true rfl)
  exact old.exE (z.exFresh (of_decide_eq_true rfl)) (of_decide_eq_true rfl)
    (of_decide_eq_true rfl)

theorem retain (E : Order.EqEnv Γ) (h : Exclude Γ X s) (c : Pf Γ (cutSet X s Y) 0)
    (u : Pf Γ (induct X) 0) : Pf Γ (induct Y) 765 := by
  have z := keepEmpty h c (u.left (of_decide_eq_true rfl))
  let p := HF.Formula.mem 0 Y.succ
  let D := p :: Γ.map (rename Fin.succ)
  have i := Atoms.Mem.bind (Γ:=Γ) (a:=p)
  have c' : Pf D (cutSet X.succ s.succ Y.succ) 0 := carry i c
  have old : Pf D (closedAt X.succ) 24 := carry i (u.right (of_decide_eq_true rfl))
  have t := keepStep (x:=0) (E.map i) (h.map i) c' old (get List.mem_cons_self)
  have f : Pf Γ (closedAt Y) 741 := by
    refine t.impI.allI.enlarge ?_ le_rfl
    exact max_le (max_le le_rfl (of_decide_eq_true rfl)) (of_decide_eq_true rfl)
  exact z.andI f (of_decide_eq_true rfl)

end NumberCases

end Q5Bounds.Frontend.SetProof.Decide
end
