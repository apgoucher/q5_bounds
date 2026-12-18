import Q5Bounds.Q5.Lower.Frontend.CodeNumeralWitness
import Q5Bounds.Q5.Lower.Frontend.CodeCheckAgreeRows

/-! # The empty set and the successor of a number belong to every inductive set -/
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
    {w : Site n} {p x t y a U z q b X : Fin n} {f : Fin n → Fin m}

open NumberCases
open private Line.rename_comp from Q5Bounds.Q5.Lower.Frontend.CodeLineTheory

structure GroundNaturals (Γ : List (HF.Formula n)) : Prop where
  eq : Order.EqEnv Γ
  ext : Order.closed n (PureZFCore.sentence .extensionality) ∈ Γ
  seed : Pf Γ NumberCases.seed 0

namespace GroundNaturals

theorem map (s : GroundNaturals Γ) (i : Force.extend f Γ Δ) : GroundNaturals Δ := by
  have e := i _ s.ext
  rw [Order.closed,Line.rename_comp,show f ∘ (Fin.elim0 : Fin 0 → Fin n) = Fin.elim0 from
    funext (fun j => j.elim0)] at e
  exact ⟨s.eq.map i,e,carry i s.seed⟩

private theorem emptyIncl (t : Pf Γ (empty a) 24) (b y : Fin n) :
    Pf Γ ((HF.Formula.mem y a).imp (.mem y b)) 64 := by
  have h : Pf Γ (N (.mem y a)) 26 :=
    (t.allE y).enlarge (max_le le_rfl (of_decide_eq_true rfl)) le_rfl
  let w := HF.Formula.mem y a
  have m : Pf (w :: Γ) w 0 := get List.mem_cons_self
  have u := Order.extra (N (.mem y b)) (ap (Order.extra w h) m)
  refine u.impI.classical.impI.enlarge ?_ (by decide)
  simp only [price,depth,K,w]; omega

private theorem succIncl (t : Pf Γ (successor x a) 24)
    (u : Pf Γ (successor x b) 24) (y : Fin n) :
    Pf Γ ((HF.Formula.mem y a).imp (.mem y b)) 300 := by
  let w := HF.Formula.mem y a
  have m : Pf (w :: Γ) w 0 := get List.mem_cons_self
  have l := Order.extra w (successorTest (pad t (by decide)) y).1
  have r := Order.extra w (successorTest (pad u (by decide)) y).2
  exact (ap r (ap l m)).impI.enlarge (max_le le_rfl (of_decide_eq_true rfl)) (by decide)

private theorem byMembers (s : GroundNaturals Γ)
    (l : Pf (Γ.map (rename Fin.succ)) ((HF.Formula.mem 0 a.succ).imp (.mem 0 b.succ)) 300)
    (r : Pf (Γ.map (rename Fin.succ)) ((HF.Formula.mem 0 b.succ).imp (.mem 0 a.succ)) 300) :
    Pf Γ (.eq a b) 340 := by
  have u := l.andI r (of_decide_eq_true rfl)
  have k := u.allI (Δ:=Γ)
  have ext := CheckUnique.extAt (get (d:=0) s.ext) a b
  exact pad (ap ext (k.enlarge (max_le le_rfl (of_decide_eq_true rfl)) le_rfl)) (by decide)

theorem sameZero (s : GroundNaturals Γ) (l : Pf Γ (empty a) 24) (r : Pf Γ (empty b) 24) :
    Pf Γ (.eq a b) 340 := by
  have l' : Pf (Γ.map (rename Fin.succ)) (empty a.succ) 24 := l.subst Fin.succ
  have r' : Pf (Γ.map (rename Fin.succ)) (empty b.succ) 24 := r.subst Fin.succ
  exact s.byMembers (pad (emptyIncl l' b.succ 0) (by decide))
    (pad (emptyIncl r' a.succ 0) (by decide))

theorem sameSucc (s : GroundNaturals Γ) (l : Pf Γ (successor x a) 24)
    (r : Pf Γ (successor x b) 24) : Pf Γ (.eq a b) 340 := by
  have l' : Pf (Γ.map (rename Fin.succ)) (successor x.succ a.succ) 24 := l.subst Fin.succ
  have r' : Pf (Γ.map (rename Fin.succ)) (successor x.succ b.succ) 24 := r.subst Fin.succ
  exact s.byMembers (succIncl l' r' 0) (succIncl r' l' 0)

theorem isZeroNumber (s : GroundNaturals Γ) (t : Pf Γ (empty a) 24) :
    Pf Γ (number a) 512 := by
  let Q := induct (0 : Fin (n+1))
  let P := andF (empty (0 : Fin (n+2))) (HF.Formula.mem 0 1)
  let D := P :: (Q :: Γ.map (rename Fin.succ)).map (rename Fin.succ)
  have k : Pf (Q :: Γ.map (rename Fin.succ)) Q 0 := get List.mem_cons_self
  have i := comp (Atoms.Mem.bind (Γ:=Γ) (a:=Q)) (Atoms.Mem.bind (a:=P))
  have p : Pf D P 0 := get List.mem_cons_self
  have u := s.map i
  have l := u.sameZero (p.left (of_decide_eq_true rfl)) (a:=0) (b:=a.succ.succ) (carry i t)
  have w : Pf D (.mem a.succ.succ 1) 351 :=
    ap (u.eq.mem l (u.eq.refl 1)) (p.right (of_decide_eq_true rfl))
  have b := (k.left (of_decide_eq_true rfl)).exE (q:=.mem a.succ 0) w
    (of_decide_eq_true rfl) (of_decide_eq_true rfl)
  exact b.impI.allI.enlarge
    (max_le (max_le le_rfl (of_decide_eq_true rfl)) (of_decide_eq_true rfl)) (by decide)

theorem isSuccNumber (s : GroundNaturals Γ) (t : Pf Γ (number x) 512)
    (g : Pf Γ (successor x a) 24) : Pf Γ (number a) 600 := by
  let Q := induct (0 : Fin (n+1))
  let P := andF (successor x.succ.succ 0) (HF.Formula.mem 0 1)
  let D := P :: (Q :: Γ.map (rename Fin.succ)).map (rename Fin.succ)
  have k : Pf (Q :: Γ.map (rename Fin.succ)) Q 0 := get List.mem_cons_self
  have j := Atoms.Mem.bind (Γ:=Γ) (a:=Q)
  have i := comp j (Atoms.Mem.bind (a:=P))
  have p : Pf D P 0 := get List.mem_cons_self
  have u := s.map i
  have g' : Pf D (successor x.succ.succ a.succ.succ) 24 := carry i g
  have l := u.sameSucc (p.left (of_decide_eq_true rfl)) g'
  have w : Pf D (.mem a.succ.succ 1) 351 :=
    ap (u.eq.mem l (u.eq.refl 1)) (p.right (of_decide_eq_true rfl))
  have v := nextMember (a:=x.succ) (carry j t) k
  have b := v.exE (q:=.mem a.succ 0) w (of_decide_eq_true rfl) (of_decide_eq_true rfl)
  exact b.impI.allI.enlarge
    (max_le (max_le le_rfl (of_decide_eq_true rfl)) (of_decide_eq_true rfl)) (by decide)

end GroundNaturals

end Q5Bounds.Frontend.SetProof.Decide
end
