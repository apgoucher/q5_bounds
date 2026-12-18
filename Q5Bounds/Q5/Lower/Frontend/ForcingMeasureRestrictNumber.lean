import Q5Bounds.Q5.Lower.Frontend.ForcingMeasureRestrictMap
/-! # Number absoluteness in the old domain

Every ambient number belongs to the old inductive set supplied with
the region. Conversely, apply the restricted definition of number to
this same set, using absoluteness of the inductive-set test. -/
set_option pp.maxSteps 1400
noncomputable section
namespace Q5Bounds.Frontend.SetProof.Measure.Restrict
open Q5Bounds.Q5.Lower
open LaverWA0 VonNeumannArithmetic
open CodeInduction
open Q5Bounds.Choice.Relativize (rel)
open SetArithmetic (rename)
open GraphKit (depth depth_and depth_ex depth_rename)
open Seed.Support (Env)
open Order.AtRank (extra)
open private Line.rename_and Line.rename_comp Line.rename_ex
  from Q5Bounds.Q5.Lower.Frontend.CodeLineTheory

variable {r n m d e k : Nat} {Γ : List (HF.Formula n)} {Δ : List (HF.Formula m)}
  {f : Fin n → Fin m} {U x y z a b c : Fin n} {P Q : HF.Formula n}
  {σ : Fin r → Fin n} {i j l : Fin r} {p q : HF.Formula r} {v : HF.Formula (r+1)}

open Superhuge
open private Line.omegaF from Q5Bounds.Q5.Lower.Frontend.CodeRegion
open private LaverWA0.VonNeumannArithmetic.inductiveSet from Q5Bounds.Theory.VonNeumannArithmetic
local notation "Ind" => LaverWA0.VonNeumannArithmetic.inductiveSet

theorem Abs.empty (i : Fin r) : Abs (empty i) :=
  Abs.forMem i Abs.bot

theorem Abs.successor (i j : Fin r) : Abs (successor i j) :=
  Abs.all (Guard.antiBoth (Guard.mem (Nat.succ_pos j.val))
    (Guard.or (Guard.mem (Nat.succ_pos i.val)) (Guard.eq (Nat.succ_pos i.val))))
    ((Abs.mem _ _).both ((Abs.mem _ _).or (Abs.eq _ _)))

theorem Abs.inductiveSet (i : Fin r) : Abs (Ind i) :=
  (Abs.exists (Guard.right (Guard.mem (Nat.succ_pos i.val))) ((Abs.empty 0).and (Abs.mem 0 i.succ))).and
    (Abs.forMem i (Abs.exists (Guard.right (Guard.mem (Nat.succ_pos _)))
      ((Abs.successor 1 0).and (Abs.mem 0 i.succ.succ))))

def exactNumbers (w : Fin n) : HF.Formula n := .all (both (.mem 0 w.succ) (number 0))
def witness (U : Fin n) : HF.Formula (n+1) :=
  andF (.mem 0 U.succ) (andF (Ind 0) (exactNumbers 0))

theorem Assumptions.omega (s : Assumptions Γ U) : Pr Γ (ex (witness U)) 72 := by
  have r := s.region
  have size : depth (rename (fun _ => U) Line.regionF) ≤ 800 :=
    (depth_rename ..).le.trans Line.region_depth
  simp only [Line.regionF,Line.rename_and] at r size
  have r' := r.right (cost (size.trans (by decide)))
  simp only [depth_and] at size
  have r'' := r'.right (cost (by rw [depth_and,depth_and]; omega))
  have h := r''.right (cost (by rw [depth_and]; omega))
  rw [Line.omegaF,Line.rename_ex,Line.rename_and,Line.rename_and] at h
  exact h

theorem omegaAt {Θ : List (HF.Formula (n+1))} (l : Pr Θ (witness U) 0)
    (i : Fin (n+1)) : Pr Θ (both (.mem i 0) (number i)) 50 := by
  exact specialize ((l.right (of_decide_eq_true rfl)).right (of_decide_eq_true rfl))
    i (of_decide_eq_true rfl)

theorem Guard.number (i : Fin r) : Guard (number i) i k := by
  intro n Γ U σ s _ _ t
  let Ω := witness U::Γ.map (rename Fin.succ)
  have h : Pr Ω (witness U) 0 := take List.mem_cons_self
  have q := omegaAt h (σ i).succ
  have m := ap (q.right (of_decide_eq_true rfl)) (extra _ (t.subst Fin.succ))
  have out := (s.fresh.push (witness U)).below (h.left (of_decide_eq_true rfl)) m
  exact pad (s.omega.exE (q:=.mem (σ i) U) out
    (of_decide_eq_true rfl) (of_decide_eq_true rfl)) (by unfold guardCost; omega)

private theorem inductiveAt (s : Assumptions Γ U) (v : Live Γ U σ 0) :
    Pr (witness U::Γ.map (rename Fin.succ)) (rel (Ind 0) U.succ (push σ))
      (24+(48+height (Ind (0:Fin (r+1))))) := by
  let Ω := witness U::Γ.map (rename Fin.succ)
  have h : Pr Ω (witness U) 0 := take List.mem_cons_self
  have old := h.left (of_decide_eq_true rfl)
  have ind := (h.right (of_decide_eq_true rfl)).left (of_decide_eq_true rfl)
  have ind' : Pr Ω (rename (push σ) (Ind 0)) 48 := ind
  let A := HF.Formula.mem 0 U.succ
  have indLive : Live (A::Ω) U.succ (push σ) 0 :=
    fun j b => by
      cases j using Fin.cases with
      | zero => exact take List.mem_cons_self
      | succ i => exact extra A (extra _ ((v i (Nat.zero_le _)).subst Fin.succ))
  have hi := (Abs.inductiveSet (0 : Fin (r+1))).down
    (((s.fresh.push (witness U)).push A).push (rename (push σ) (Ind 0)))
    (indLive.add _) (of_decide_eq_true rfl) (take List.mem_cons_self)
  exact (hi.inlineProof (extra A ind')).inlineProof old

private theorem readNumber (sm : depth (number i) ≤ 420)
    (t : Pr Γ (rel (number i) U σ) 0) :
    Pr (Γ.map (rename Fin.succ)) (.imp (.mem 0 U.succ)
      (.imp (rel (Ind 0) U.succ (push σ)) (.mem (σ i).succ 0))) 2 := by
  have sz := (relDepth (number i) U σ).trans (Nat.mul_le_mul_left 2 sm)
  rw [VonNeumannArithmetic.number, rel] at t sz
  exact t.fresh.enlarge (max_le le_rfl (cost (sz.trans (by decide)))) le_rfl

theorem Abs.number (i : Fin r) : Abs (number i) := by
  constructor
  · exact Down.all (Down.imp (Abs.inductiveSet 0).up (Abs.mem i.succ 0).down)
  intro n Γ U σ s v sm t
  let Ω := witness U::Γ.map (rename Fin.succ)
  have h : Pr Ω (witness U) 0 := take List.mem_cons_self
  have old := h.left (of_decide_eq_true rfl)
  have m := ap (ap (extra (witness U) (readNumber sm t)) old) (inductiveAt s v)
  have q := omegaAt h (σ i).succ
  have out := ap (q.left (of_decide_eq_true rfl)) m
  have len : depth (VonNeumannArithmetic.number i) =
      depth (Ind (0:Fin (r+1))) + 2 := by
    simp only [VonNeumannArithmetic.number,depth]
    omega
  exact pad (s.omega.exE (q:=rename σ (VonNeumannArithmetic.number i)) out
    (of_decide_eq_true rfl) (room (by rw [depth_rename]; omega))) (by unfold height; rw [len]; omega)

end Q5Bounds.Frontend.SetProof.Measure.Restrict
end
