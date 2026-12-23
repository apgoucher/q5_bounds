import Q5Bounds.Q5.Lower.Frontend.ForcingMeasureRestrictTransfer
import Q5Bounds.Q5.Lower.Frontend.ForcingMeasureRestrictNumber
import Q5Bounds.Q5.Lower.Frontend.ForcingMeasureRestrictGraph
import Q5Bounds.Q5.Lower.Frontend.CodeSiteTagCode
import Q5Bounds.Q5.Lower.Two.Theory

/-! Restricting the huge-pair witnesses is one ordinary deduction at the
measure rank. The live names are precisely the two old coordinates. -/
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
open Two (domain orderType hugeAt)
attribute [local irreducible] Guard

theorem Abs.cardinal (i : Fin r) : Abs (uncountableCardinal i) := by
  unfold Superhuge.uncountableCardinal
  refine (Abs.ordinal i).and ((Abs.exMem _ ?_).and (Abs.forMem _ ?_))
  · exact Abs.all (Guard.antiBoth (Guard.mem (of_decide_eq_true rfl)) (Guard.number 0))
      ((Abs.mem _ _).both (Abs.number _))
  · exact (Abs.exists (Guard.left (Guard.mapOn (i:=0) (j:=1) (l:=i.succ.succ) (of_decide_eq_true rfl) (Nat.succ_pos _)))
      (Abs.bijective _ _ _)).neg

theorem Abs.orderType (i j : Fin r) : Abs (orderType i j) := by
  unfold Two.orderType
  refine Abs.exMem _ ?_
  refine Abs.exists (Guard.left (Guard.left (Guard.mapOn (of_decide_eq_true rfl) (Nat.succ_pos _))))
    ((Abs.bijective _ _ _).and (Abs.and ?_ (Abs.entry _ _ _)))
  unfold Two.increasing
  refine Abs.all (Guard.antiAll (i:=0) (Guard.antiAll (i:=1) (Guard.antiAll (i:=2)
    (Guard.antiLeft (Guard.first (i:=4) (of_decide_eq_true rfl)))))) ?_
  refine Abs.all (Guard.antiAll (i:=0) (Guard.antiAll (i:=1)
    (Guard.antiRight (Guard.antiLeft (Guard.first (i:=4) (of_decide_eq_true rfl)))))) ?_
  refine Abs.all (Guard.antiAll (i:=0) (Guard.antiLeft (Guard.second (i:=4) (of_decide_eq_true rfl)))) ?_
  refine Abs.all (Guard.antiRight (Guard.antiLeft (Guard.second (i:=4) (of_decide_eq_true rfl)))) ?_
  exact (Abs.entry _ _ _).imp ((Abs.entry _ _ _).imp ((Abs.mem _ _).both (Abs.mem _ _)))

theorem Abs.domain (i j l : Fin r) : Abs (domain i j l) := by
  unfold Two.domain
  exact Abs.all (Guard.antiBoth (Guard.mem (Nat.succ_pos _))
    (Guard.left (Guard.subset (Nat.succ_pos _))))
    ((Abs.mem _ _).both ((Abs.subset _ _).and (Abs.orderType _ _)))

theorem Abs.filter (i j : Fin r) : Abs (ultrafilter i j) := by
  unfold Superhuge.ultrafilter
  dsimp only
  refine (Abs.mem j i).and ((Abs.forMem i ?_).and (Abs.and ?_ (Abs.and ?_ ?_)))
  · exact (Abs.subset _ _).and (Abs.exists (Guard.mem (of_decide_eq_true rfl)) (Abs.mem _ _))
  · refine Abs.all (Guard.antiAll (i:=0) (Guard.antiLeft (Guard.mem
      (Nat.succ_le_succ (Nat.succ_pos _))))) ?_
    refine Abs.all (Guard.antiRight (Guard.antiRight (Guard.antiLeft
      (Guard.subset (Nat.succ_pos _))))) ?_
    exact (Abs.mem _ _).imp ((Abs.subset _ _).imp ((Abs.subset _ _).imp (Abs.mem _ _)))
  · refine Abs.all (Guard.antiAll (i:=0) (Guard.antiLeft (Guard.mem
      (Nat.succ_le_succ (Nat.succ_pos _))))) ?_
    refine Abs.all (Guard.antiRight (Guard.antiLeft (Guard.mem (Nat.succ_pos _)))) ?_
    exact (Abs.mem _ _).imp ((Abs.mem _ _).imp
      (Abs.exMem _ ((Abs.subset _ _).and (Abs.subset _ _))))
  · refine Abs.all (Guard.antiLeft (Guard.subset (Nat.succ_pos _))) ?_
    exact (Abs.subset _ _).imp ((Abs.mem _ _).or
      (Abs.exMem _ (Abs.forMem 0 (Abs.mem _ _).neg)))

theorem Abs.fine (i j : Fin r) : Abs (fine i j) :=
  Abs.forMem j (Abs.exMem _ (Abs.forMem 0 (Abs.mem _ _)))

theorem Abs.forEntry {v : HF.Formula (r+2)} (i : Fin r) (a : Abs v) :
    Abs (.all (.all (.imp (VonNeumannArithmetic.entry i.succ.succ 1 0) v))) :=
  Abs.all (Guard.antiAll (i:=0) (Guard.antiLeft
    (Guard.first (i:=i.succ.succ) (j:=1) (l:=0) (Nat.succ_le_succ (Nat.succ_pos i.val)))))
    (Abs.all (Guard.antiLeft (Guard.second (i:=i.succ.succ) (j:=1) (l:=0) (Nat.succ_pos _)))
      ((Abs.entry _ _ _).imp a))

theorem Abs.complete (i j : Fin r) : Abs (complete i j) := by
  unfold Superhuge.complete
  refine Abs.forMem j (Abs.all (Guard.antiLeft (Guard.mapOn (of_decide_eq_true rfl) (Nat.succ_pos _)))
    ((Abs.mapOn _ _ _).imp (Abs.exMem _ ?_)))
  exact Abs.forEntry (r:=r+3) 1 (Abs.subset _ _)

theorem Abs.normal (i j : Fin r) : Abs (normal i j) := by
  unfold Superhuge.normal
  dsimp only
  refine Abs.forMem i (Abs.all (Guard.antiLeft (Guard.mapOn (of_decide_eq_true rfl) (Nat.succ_pos _)))
    ((Abs.mapOn _ _ _).imp ((Abs.forEntry (r:=r+2) 0 (Abs.mem _ _)).imp ?_)))
  refine Abs.exists (Guard.exists (i:=0) (Guard.left (Guard.mem
    (Nat.succ_le_succ (Nat.succ_pos _))))) ?_
  exact Abs.exists (Guard.right (Guard.left (Guard.mem (Nat.succ_pos _))))
    ((Abs.mem _ _).and ((Abs.mem _ _).and ((Abs.subset _ _).and
      (Abs.forMem 0 (Abs.entry _ _ _)))))

theorem Abs.huge (i j : Fin r) : Abs (hugeAt i j) := by
  unfold Two.hugeAt
  dsimp only
  refine (Abs.mem _ _).and ((Abs.cardinal i).and ((Abs.cardinal j).and ?_))
  refine Abs.exists (Guard.exists (i:=0) (Guard.left
    (Guard.domain (Nat.succ_le_succ (Nat.succ_pos _))))) ?_
  refine Abs.exists (Guard.right (Guard.left (Guard.filter (of_decide_eq_true rfl)))) ?_
  exact (Abs.domain _ _ _).and ((Abs.filter _ _).and ((Abs.fine _ _).and
    ((Abs.complete _ _).and (Abs.normal _ _))))

private theorem renameRestrictRel (p : HF.Formula k) (U : Fin n) (ρ : Fin k → Fin n) (g : Fin n → Fin m) :
    rename g (rel p U ρ) = rel p (g U) (g ∘ ρ) := by
  induction p generalizing m n with
  | bot | eq | mem => rfl
  | imp p q ih jh => rw [rel,rename,ih,jh,rel]
  | all p ih =>
    rw [rel,rename,rename,rename,ih,rel]
    refine congrArg HF.Formula.all (congrArg (HF.Formula.imp _) (congrArg (rel p (g U).succ) ?_))
    funext i
    exact Fin.cases rfl (fun _ => rfl) i

private theorem innerAt (U x y : Fin n) :
    inner U x y = rel bigTest U (SetArithmetic.two x y) := by
  rw [inner,innerTest,renameRestrictRel,SetArithmetic.two_map]
  rfl

private theorem livePair (mx : Pr Γ (.mem x U) 0) (my : Pr Γ (.mem y U) 0) :
    Live Γ U (SetArithmetic.two x y) 0 := by
  intro i _
  cases i using Fin.cases with
  | zero => exact mx
  | succ _ => exact my

private theorem bigAbs : Abs bigTest := Abs.huge 0 1

private theorem heightBound (h : depth p ≤ 210) : height p ≤ 10^9 := by
  unfold height; omega

theorem lowerAt (s : Assumptions Γ U) (mx : Pr Γ (.mem x U) 0)
    (my : Pr Γ (.mem y U) 0) (h : Pr Γ (big x y) 0) :
    Pr Γ (inner U x y) (10^9) := by
  rw [innerAt]
  have v := depthBig
  exact pad (bigAbs.down s (livePair mx my) (v.trans (by decide)) h)
    (heightBound v)

theorem downAt (s : Assumptions Γ U) : Pr Γ (Measure.down U) (10^10) := by
  let A := HF.Formula.mem 0 U.succ
  let B := HF.Formula.mem 0 U.succ.succ
  let C := big (1 : Fin (n+2)) 0
  have t := (((s.fresh.push A).fresh.push B).push C)
  have a : Pr (A::Γ.map (rename Fin.succ)) A 0 := take List.mem_cons_self
  have u := lowerAt (x:=1) (y:=0) t (extra C (extra B (a.subst Fin.succ)))
    (take (.tail _ List.mem_cons_self)) (take List.mem_cons_self)
  have l : depth (big (1 : Fin (n+2)) 0) ≤ 210 :=
    (depth_rename ..).le.trans depthBig
  have r : depth (inner U.succ.succ 1 0) ≤ 420 :=
    (depth_rename ..).le.trans depthInner
  exact u.impI.impI.allI.impI.allI.enlarge
    (by simp only [A,B,C,price,R,depth]; omega) (by decide)

end Q5Bounds.Frontend.SetProof.Measure.Restrict
end
