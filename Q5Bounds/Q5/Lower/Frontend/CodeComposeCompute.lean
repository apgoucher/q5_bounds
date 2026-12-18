import Q5Bounds.Q5.Lower.Frontend.CodeComposeCoverage

/-! # The hierarchy calculation by ordinary induction -/
noncomputable section
namespace Q5Bounds.Frontend.SetProof.Order.Compose
open Q5Bounds.Q5.Lower
open LaverWA0 VonNeumannArithmetic
open CodeInduction CodeInduction.ForcedFinish
open GraphKit (depth depth_rename depth_and depth_ex)
open GraphKit.Orders (relationF dep_relation)
open Force (Pf K get ap pad)
open SetArithmetic (rename two three)
open private Line.rename_and Line.rename_ex Line.rename_comp from Q5Bounds.Q5.Lower.Frontend.CodeLineTheory

variable {n m d e : Nat} {Γ : List (HF.Formula n)} {Ω : List (HF.Formula 1)}
  {x y z u v w : Fin n} {p q : HF.Formula n}

open Q5Bounds.Choice.SetForcing
open Q5Bounds.Choice.SetForcing.Certificate (tripleF)
open Q5Bounds.Choice.SetForcing.Term (consistentF)
open GraphKit.Orders (stepF regularF coordinateF inLevelF cutF rawF dep_step
  dep_coord dep_cut dep_raw dep_in dep_triple dep_con)
open Q5Bounds.Theory (ordinalFormula transitiveFormula)
open Line.Ground (beforeF progressiveF inductionF depth_induction)
open Foundation (close reopenAt)
variable {g s t r a b c : Fin n} {Δ : List (HF.Formula m)} {σ : Fin n → Fin m}

theorem Calc.push (k : Calc Γ g s u) (p : HF.Formula n) : Calc (p :: Γ) g s u :=
  ⟨extra _ k.ih,extra _ k.ord,k.recd.under p⟩

theorem Calc.full (k : Calc Γ g s u) : Pf Γ (levelLaw s u) 417 := by
  let p := HF.Formula.mem 0 s.succ
  have a := (k.next p).subset (t:=0) (get List.mem_cons_self)
  let q := HF.Formula.mem 0 u.succ
  let r := lowerBound 0 s.succ
  have b := (k.next q).toLower (x:=0) (get List.mem_cons_self)
  have f : Calc (Γ.map (rename Fin.succ)) g.succ s.succ u.succ := by
    have i := Force.carry (up Γ) k.ih
    rw [earlier,rename,rename,renLevelAt] at i
    exact ⟨i,Force.carry (up Γ) k.ord,k.recd.map (up Γ)⟩
  have c := (f.push r).ofLower (x:=0) ⟨get List.mem_cons_self,small (lowerDepth ..)⟩
  have h := (done a).imp.all.leftRight ((done b).imp.leftRight (done c).imp).all
  exact h (small (levelLawDepth s u))

theorem computed (ih : Pf Γ (earlier s) 0) (ord : Pf Γ (ordinalFormula s) 0)
    (h : Pf Γ (level s u) 0) : Pf Γ (levelLaw s u) 465 := by
  have a := (Hit.mk h (small (levelDepth ..))).graph
  let P := record 0 s.succ u.succ
  have i := Force.carry (added P Γ) ih
  rw [earlier,rename,rename,renLevelAt] at i
  have k : Calc (P :: Γ.map (rename Fin.succ)) 0 s.succ u.succ :=
    ⟨i,Force.carry (added P Γ) ord,a.opened⟩
  refine a.elim (e:=417) ?_ (small (levelLawDepth s u))
  rw [renLaw]
  exact done k.full

theorem progressQ (Γ : List (HF.Formula n)) :
    Pf Γ (.all (.imp (earlier 0) (levelAt 0))) 479 := by
  let i := earlier (0 : Fin (n+1))
  let o := ordinalFormula (0 : Fin (n+1))
  let Δ := o :: i :: Γ.map (rename Fin.succ)
  let P := level (Fin.succ (0 : Fin (n+1))) 0
  have a : Pf Δ i 0 := get (.tail _ List.mem_cons_self)
  have b : Pf Δ o 0 := get List.mem_cons_self
  have c := Force.carry (added P Δ) a
  rw [show i = earlier 0 from rfl,earlier,rename,rename,renLevelAt] at c
  have r := computed (s:=1) (u:=0) c (Force.carry (added P Δ) b) (get List.mem_cons_self)
  have q : Goal Γ (.all (.imp (earlier 0) (levelAt 0))) 479 := (done r).imp.all.imp.imp.all
  have j := levelAtDepth (0 : Fin (n+1))
  have k := levelAtDepth (0 : Fin (n+2))
  exact q (by simp only [earlier,depth]; omega)

theorem levelsOf (h : closed n (close (inductionF Q)) ∈ Γ) :
    Pf Γ (.all (levelAt 0)) (2^100) := by
  have a : Pf Γ (closed n (inductionF Q)) 0 := get h
  simp only [closed,inductionF,progressiveF,beforeF,Q,rename,renLevelAt] at a
  have z : Pf Γ ((HF.Formula.all (.imp (earlier 0) (levelAt 0))).imp (.all (levelAt 0))) 0 := a
  exact pad (ap z (progressQ Γ)) (by decide)

end Q5Bounds.Frontend.SetProof.Order.Compose
end
