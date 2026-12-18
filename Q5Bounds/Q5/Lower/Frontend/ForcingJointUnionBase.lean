import Q5Bounds.Q5.Lower.Frontend.ForcingJointThrough
import Q5Bounds.Q5.Lower.Frontend.CodeCheckAdjoinExists

/-! # Membership of the union and comparison of two support bounds -/

noncomputable section
namespace Q5Bounds.Frontend.SetProof.Order.Compose.Joint.Ordinals
open Q5Bounds.Q5.Lower
open LaverWA0 VonNeumannArithmetic
open CodeInduction CodeInduction.ForcedFinish
open GraphKit (depth depth_rename depth_and depth_ex)
open Force (Pf K get ap pad carry)
open SetArithmetic (rename two three)
open private Line.rename_and Line.rename_ex Line.rename_comp from Q5Bounds.Q5.Lower.Frontend.CodeLineTheory
open GraphKit.Orders (inLevelF dep_in regularF coordinateF stepF cutF)
open Q5Bounds.Theory (ordinalFormula)
variable {n m d e : Nat} {Γ : List (HF.Formula n)} {Δ : List (HF.Formula m)}
  {x y z t a b c w s u v r g : Fin n} {f : Fin n → Fin m} {Ω : List (HF.Formula 1)}

open Atoms.Equation (joinIn join Unions joinIntro makeSet openOne)
open private Order.orLeft Order.orRight from Q5Bounds.Q5.Lower.Frontend.CodeOrderDoubleton

variable {P : Fin n}

private theorem outOfPair (E : EqEnv Γ) (h : Pf Γ (doubleton x y P) 48)
    (i : Pf Γ (.mem v P) 24) (j : Pf Γ (.mem w v) 24) :
    Pf Γ (orF (.mem w x) (.mem w y)) 121 := by
  have l : Pf (.eq v x :: Γ) (orF (.mem w x) (.mem w y)) 97 :=
    Order.orLeft ((E.push _).move (get List.mem_cons_self) (pad (extra _ j) (by decide)))
      (of_decide_eq_true rfl) (of_decide_eq_true rfl)
  have r : Pf (.eq v y :: Γ) (orF (.mem w x) (.mem w y)) 97 :=
    Order.orRight ((E.push _).move (get List.mem_cons_self) (pad (extra _ j) (by decide)))
      (of_decide_eq_true rfl) (of_decide_eq_true rfl)
  exact orCases (doubletonOut h i) l r (of_decide_eq_true rfl)
    (of_decide_eq_true rfl) (of_decide_eq_true rfl)

private theorem outOfJoin (E : EqEnv Γ) (h : Pf Γ (doubleton x y P) 48)
    (u : Pf Γ (join P z) 0) (m : Pf Γ (.mem w z) 0) :
    Pf Γ (orF (.mem w x) (.mem w y)) 169 := by
  have a : Pf Γ (andF ((HF.Formula.mem w z).imp (joinIn P w))
      ((joinIn P w).imp (.mem w z))) 2 :=
    (u.allE w).enlarge (of_decide_eq_true rfl) le_rfl
  have k := ap (a.left (of_decide_eq_true rfl)) m
  refine openOne (e:=121) k (of_decide_eq_true rfl) (of_decide_eq_true rfl) ?_
  intro Δ i p
  exact outOfPair (v:=0) (x:=x.succ) (y:=y.succ) (w:=w.succ) (P:=P.succ)
    (E.map i) (carry i h) (p.left (of_decide_eq_true rfl)) (p.right (of_decide_eq_true rfl))

theorem coverJoin (E : EqEnv Γ) (h : Pf Γ (doubleton x y P) 0)
    (u : Pf Γ (join P z) 0) : Pf Γ (cover x y z) 175 := by
  have i := added (.mem 0 z.succ) Γ
  have b := outOfJoin (x:=x.succ) (y:=y.succ) (w:=0) (P:=P.succ) (z:=z.succ)
    (E.map i) (pad (carry i h) (by decide)) (carry i u) (get List.mem_cons_self)
  exact (done b).imp.all (of_decide_eq_true rfl)

theorem subJoin (m : Pf Γ (.mem x P) 80) (u : Pf Γ (join P z) 0) :
    Pf Γ (sub x z) 123 := by
  have i := added (.mem 0 x.succ) Γ
  have b := joinIntro (x:=x.succ) (S:=P.succ) (z:=0) (T:=z.succ)
    (carry i u) (carry i m) (get (d:=0) List.mem_cons_self)
  exact (done b).imp.all (of_decide_eq_true rfl)

theorem coverAt (h : Pf Γ (cover x y z) 256) (m : Pf Γ (.mem w z) 24) :
    Hit Γ (orF (.mem w x) (.mem w y)) 259 :=
  ((Hit.mk h (of_decide_eq_true rfl)).atSlot w).ap m

/-- The selected bound may already be the old bound, a larger ordinal,
or an equal ordinal given by a different variable. -/
inductive Rise (Γ : List (HF.Formula n)) (u : Fin n) : Fin n → Prop
  | same : Rise Γ u u
  | strict {v : Fin n} (h : Pf Γ (.mem u v) 0) : Rise Γ u v
  | equal {v : Fin n} (h : Pf Γ (.eq u v) 0) : Rise Γ u v

theorem Rise.map (h : Rise Γ u v) (i : Force.extend f Γ Δ) : Rise Δ (f u) (f v) := by
  cases h with
  | same => exact .same
  | strict h => exact .strict (carry i h)
  | equal h => exact .equal (carry i h)

theorem chooseBound {A : HF.Formula n} (k : Inputs Γ)
    (o : Pf Γ (ordinalFormula s) 48) (l : Pf Γ (.mem u s) 24)
    (r : Pf Γ (.mem v s) 24) (size : depth A ≤ 430)
    (body : ∀ {Ξ : List (HF.Formula n)}, (∀ p ∈ Γ, p ∈ Ξ) → ∀ j, Rise Ξ u j →
      Rise Ξ v j → Pf Ξ (.mem j s) 24 → Pf Ξ (ordinalFormula j) 152 → Pf Ξ A (2^101)) :
    Pf Γ A (2^110+74) := by
  let C := orF (.mem v u) (.eq u v)
  have ou := ordinalDown o l
  have ov := ordinalDown o r
  have g : Hit Γ (orF (.mem u v) C) (2^110+54) :=
    ⟨k.compare (pad ou (by decide)) (pad ov (by decide)),of_decide_eq_true rfl⟩
  have h : Hit (C :: Γ) (orF (.mem v u) (.eq u v)) 0 :=
    ⟨get List.mem_cons_self,of_decide_eq_true rfl⟩
  refine Decide.Graph.casesOr (e:=2^101) (j:=2^101+20) g size ?_
    (Decide.Graph.casesOr (e:=2^101) (j:=2^101) h size ?_ ?_)
  · exact body (fun _ j => .tail _ j) v (.strict (get List.mem_cons_self)) .same
      (extra _ r) (extra _ ov)
  · exact body (fun _ j => .tail _ (.tail _ j)) u .same (.strict (get List.mem_cons_self))
      (extra _ (extra _ l)) (extra _ (extra _ ou))
  · exact body (fun _ j => .tail _ (.tail _ j)) v (.equal (get List.mem_cons_self)) .same
      (extra _ (extra _ r)) (extra _ (extra _ ov))

end Q5Bounds.Frontend.SetProof.Order.Compose.Joint.Ordinals
end
