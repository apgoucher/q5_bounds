import Q5Bounds.Q5.Lower.Frontend.ForcingCheckLowBase

/-! # A least member bound inside a regular level -/
noncomputable section
namespace Q5Bounds.Frontend.SetProof.Hierarchy.FirstHead.CheckLow
open Q5Bounds.Q5.Lower
open LaverWA0 VonNeumannArithmetic
open CodeInduction
open GraphKit (depth depth_rename depth_and depth_ex)
open GraphKit.Orders (regularF inLevelF dep_in)
open Force (Pf K T N checkAt pad get ap carry comp)
open SetArithmetic (rename two three)
open Order.Compose Order.Compose.Joint
open Decide
open Line.Ground (inductionF progressiveF beforeF depth_induction)
open private Line.rename_and Line.rename_ex Line.rename_comp
  from Q5Bounds.Q5.Lower.Frontend.CodeLineTheory
variable {n m e : Nat} {Γ : List (HF.Formula n)} {Δ : List (HF.Formula m)}
    {f : Fin n → Fin m} {κ L b s u v z d j t x y A C R h g k U : Fin n}
open Q5Bounds.Frontend.SetProof.Order (extra added)
open Foundation (close reopenAt)

private def priorBound (s u κ : Fin n) :=
  HF.Formula.all ((HF.Formula.mem 0 s.succ).imp (seek 0 u.succ κ.succ))

private theorem priorSize (s u κ : Fin n) : depth (priorBound s u κ) ≤ 78 := by
  have a := seekDepth 0 u.succ κ.succ
  simp only [priorBound,depth]
  omega

private theorem choose (r : Pf Γ (regularF κ) 24) (ih : Pf Γ (priorBound s u κ) 0)
    (sk : Pf Γ (.mem s κ) 0) (p : Pf Γ (Order.Compose.bounded u s) 0)
    (no : Pf Γ (N (found u κ)) 0) : Pf Γ (found u κ) 149 := by
  let A := HF.Formula.mem 0 s.succ
  let B := Order.Compose.bounded u.succ 0
  let Δ := B :: A :: Γ.map (rename Fin.succ)
  have js : Pf Δ A 0 := get (.tail _ List.mem_cons_self)
  have i : Force.extend Fin.succ Γ Δ := fun _ h => .tail _ (.tail _ (List.mem_map_of_mem h))
  have y := carry i (ordOfReg r)
  rw [renOrd] at y
  have jk : Pf Δ (.mem 0 κ.succ) 78 := trans y (carry i sk) js
  have b : Pf Δ B 0 := get List.mem_cons_self
  have t := (Hit.mk ih (small (priorSize ..))).fresh
  have earlier := (t.under A).under B
  have m : Pf Δ (found u.succ κ.succ) 80 := ap (ap (ap earlier.pf js) jk) b
  have neg := carry i no
  rw [N,rename,renFound] at neg
  have bad : Pf Δ .bot 81 := ap neg m
  have smallAt : Goal Γ (minimal u s) 113 :=
    (done p).leftRight (done bad).imp.imp.all
  refine Goal.witness (P:=andF (.mem 0 κ.succ) (minimal u.succ 0)) s ?_
    (small (foundDepth ..))
  rw [Line.rename_and,rename,renMin]
  exact (done sk).leftRight smallAt

private theorem advanceLeast (r : Pf Γ (regularF κ) 24) (ih : Pf Γ (priorBound s u κ) 0) :
    Goal Γ (seek s u κ) 164 := by
  let A := HF.Formula.mem s κ
  let B := Order.Compose.bounded u s
  let Q := N (found u κ)
  let Δ := B :: A :: Γ
  have no : Pf (Q :: Δ) Q 0 := get List.mem_cons_self
  have t := choose (extra Q (extra B (extra A r))) (extra Q (extra B (extra A ih)))
    (get (.tail _ (.tail _ List.mem_cons_self))) (get (.tail _ List.mem_cons_self)) no
  have y : Pf Δ (found u κ) 160 := by
    apply (ap no t).impI.classical.enlarge _ le_rfl
    have f := foundDepth u κ
    simp only [price,K,depth,Q]
    omega
  exact (done y).imp.imp

theorem least (a : CheckRank.Frame Γ κ L) (u : Fin n)
    (law : Order.closed n (close (inductionF leastP)) ∈ Γ)
    (l : Pf Γ (.mem u L) 24) : Hit Γ (found u κ) (2^100+105) := by
  let P := priorBound 0 u.succ κ.succ
  have m := seekDepth 0 u.succ κ.succ
  have j := priorSize 0 u.succ κ.succ
  have adv := advanceLeast (u:=u.succ) (s:=0) (a.map (added P Γ)).reg
    (get List.mem_cons_self)
  have g : Pf Γ (.all (P.imp (seek 0 u.succ κ.succ))) 170 :=
    adv.imp.all (by simp only [P,depth]; omega)
  have h := reopenAt (p:=inductionF leastP) (two u κ)
    (by rw [depth_induction,leastP]; have w := seekDepth (0 : Fin 3) 1 2; omega) law
  simp only [leastP,inductionF,progressiveF,beforeF,rename,renSeek] at h
  have b : Pf Γ ((HF.Formula.all (P.imp (seek 0 u.succ κ.succ))).imp
      (.all (seek 0 u.succ κ.succ))) 4 := h
  have y := (Hit.mk (ap b g) (by rw [depth]; omega)).fresh
  have t := a.bound l
  have r := (y.under _).ap t.opened.left.pf
  refine ⟨t.elim (e:=175) ?_ (small (foundDepth ..)),small (foundDepth ..)⟩
  rw [renFound]
  exact done (r.ap t.opened.right.pf).pf

end Q5Bounds.Frontend.SetProof.Hierarchy.FirstHead.CheckLow
end
