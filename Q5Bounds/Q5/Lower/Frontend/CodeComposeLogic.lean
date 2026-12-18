import Q5Bounds.Q5.Lower.Frontend.CodeComposeBase

/-! # Bounded set proofs under newly introduced conditions -/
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

variable {P : HF.Formula (n+1)} {l : Nat}

structure Hit (Γ : List (HF.Formula n)) (p : HF.Formula n) (d : Nat) : Prop where
  pf : Pf Γ p d
  size : depth p ≤ 430

theorem Hit.left (a : Hit Γ (andF p q) d) : Hit Γ p (d+24) := by
  have r := a.size
  refine ⟨a.pf.left (fits r),?_⟩
  rw [depth_and] at r
  omega

theorem Hit.right (a : Hit Γ (andF p q) d) : Hit Γ q (d+24) := by
  have r := a.size
  refine ⟨a.pf.right (fits r),?_⟩
  rw [depth_and] at r
  omega

theorem Hit.fresh (a : Hit Γ (.all P) d) :
    Hit (Γ.map (rename Fin.succ)) P (d+2) := by
  have r := a.size
  refine ⟨a.pf.fresh.enlarge (max_le le_rfl (fits r)) le_rfl,?_⟩
  rw [depth] at r
  omega

theorem Hit.atSlot (a : Hit Γ (.all P) d) (x : Fin n) :
    Hit Γ (rename (SetProof.atSlot x) P) (d+2) := by
  have r := a.size
  refine ⟨(a.pf.allE x).enlarge (max_le le_rfl (fits r)) le_rfl,?_⟩
  rw [depth_rename]
  rw [depth] at r
  omega

theorem Hit.ap (a : Hit Γ (p.imp q) d) (u : Pf Γ p e) : Hit Γ q (max d e+1) := by
  have r := a.size
  refine ⟨Force.ap a.pf u,?_⟩
  rw [depth] at r
  omega

theorem Hit.under (a : Hit Γ p d) (q : HF.Formula n) : Hit (q :: Γ) p d :=
  ⟨extra _ a.pf,a.size⟩

theorem Hit.map (a : Hit Γ p d) (h : Force.extend σ Γ Δ) : Hit Δ (rename σ p) d :=
  ⟨Force.carry h a.pf,(depth_rename _ _).le.trans a.size⟩

def Goal (Γ : List (HF.Formula n)) (p : HF.Formula n) (d : Nat) :=
  depth p ≤ 430 → Pf Γ p d

theorem done (a : Pf Γ p d) : Goal Γ p d := fun _ => a

theorem Goal.leftRight (a : Goal Γ p d) (b : Goal Γ q e) :
    Goal Γ (andF p q) (max d e+24) := by
  intro r
  have h := r
  rw [depth_and] at h
  exact (a (by omega)).andI (b (by omega)) (fits r)

theorem Goal.imp (a : Goal (p :: Γ) q d) : Goal Γ (p.imp q) (d+2) := by
  intro r
  have h := r
  rw [depth] at h
  exact (a (by omega)).impI.enlarge (max_le le_rfl (fits r)) le_rfl

theorem Goal.all (a : Goal (Γ.map (rename Fin.succ)) P d) : Goal Γ (.all P) (d+4) := by
  intro r
  have h := r
  rw [depth] at h
  exact (a (by omega)).allI.enlarge (max_le le_rfl (fits r)) le_rfl

theorem Goal.witness (x : Fin n) (a : Goal Γ (rename (SetProof.atSlot x) P) d) :
    Goal Γ (ex P) (d+12) := by
  intro r
  have h := r
  rw [depth_ex] at h
  exact Deriv.exI x (a (by rw [depth_rename]; omega)) (fits r)

theorem Goal.raise (a : Goal Γ p d) (h : d ≤ e) : Goal Γ p e := fun r => pad (a r) h

theorem Hit.elim (a : Hit Γ (ex P) d)
    (b : Goal (P :: Γ.map (rename Fin.succ)) (rename Fin.succ p) e) :
    Goal Γ p (max d e+48) := by
  intro r
  exact a.pf.exE (b ((depth_rename _ _).le.trans r)) (room a.size) (room r)

theorem small {l : Nat} (h : depth p ≤ l) (b : l ≤ 430 := by decide) :
    depth p ≤ 430 := h.trans b

theorem source {P : HF.Formula 0} {k : Nat} (a : closedAtInput P ∈ Ω) :
    closed (k+1) P ∈ base k Ω := by
  have u : rename (fun _ => Fin.last k) (closedAtInput P) ∈ base k Ω :=
    List.mem_map_of_mem a
  rw [closedAtInput,Line.rename_comp,show ((fun _ : Fin 1 => Fin.last k) ∘
      (Fin.elim0 : Fin 0 → Fin 1)) = Fin.elim0 from funext fun i => i.elim0] at u
  exact u

end Q5Bounds.Frontend.SetProof.Order.Compose
end
