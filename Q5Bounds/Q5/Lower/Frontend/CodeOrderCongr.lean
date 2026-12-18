import Q5Bounds.Q5.Lower.Frontend.CodeOrderCompose

/-! # Bidirectional implications in changing contexts -/
noncomputable section
namespace Q5Bounds.Frontend.SetProof.Order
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
open GraphKit.Orders (regularF stepF dep_step)
open private Order.allCongr Order.impCongr from Q5Bounds.Q5.Lower.Frontend.CodeOrderTransport

variable {p' q' : HF.Formula n} {s g f t : Fin n}

namespace Change

def Match (Γ : List (HF.Formula n)) (p q : HF.Formula n) :=
  depth p ≤ 400 → depth q ≤ 400 →
  Pf Γ (p.imp q) (64+12*(depth p + depth q)) ∧
  Pf Γ (q.imp p) (64+12*(depth p + depth q))

theorem same : Match Γ p p := by
  intro h _
  have c : Pf (p :: Γ) p 0 := get List.mem_cons_self
  have b : Pf Γ (p.imp p) 2 := by
    apply c.impI.enlarge _ le_rfl
    simp only [K,price,depth]
    omega
  exact ⟨pad b (by omega),pad b (by omega)⟩

theorem imp (a : Match Γ p p') (b : Match Γ q q') :
    Match Γ (p.imp q) (p'.imp q') := by
  intro h k
  rw [depth] at h k
  obtain ⟨a₁,a₂⟩ := a (by omega) (by omega)
  obtain ⟨b₁,b₂⟩ := b (by omega) (by omega)
  simp only [depth]
  constructor
  · apply pad (Order.impCongr a₂ b₁ ?_) (by omega)
    simp only [depth]; omega
  · apply pad (Order.impCongr a₁ b₂ ?_) (by omega)
    simp only [depth]; omega

theorem all {P Q : HF.Formula (n+1)}
    (a : Match (Γ.map (rename Fin.succ)) P Q) : Match Γ (.all P) (.all Q) := by
  intro h k
  rw [depth] at h k
  obtain ⟨a₁,a₂⟩ := a (by omega) (by omega)
  simp only [depth]
  constructor
  · apply pad (Order.allCongr a₁ ?_) (by omega)
    simp only [depth]; omega
  · apply pad (Order.allCongr a₂ ?_) (by omega)
    simp only [depth]; omega

theorem and (a : Match Γ p p') (b : Match Γ q q') :
    Match Γ (andF p q) (andF p' q') :=
  imp (imp a (imp b same)) same

theorem existsCase {P Q : HF.Formula (n+1)}
    (a : Match (Γ.map (rename Fin.succ)) P Q) : Match Γ (ex P) (ex Q) :=
  imp (all (imp a same)) same

theorem domain (h : Pf (p :: Γ) (q.imp q') d)
    (r : depth (p.imp q) ≤ 400) (s : depth (p.imp q') ≤ 400) :
    Pf Γ ((p.imp q).imp (p.imp q')) (d+6) := by
  let Δ := p :: p.imp q :: Γ
  have b : Pf Δ (p.imp q) 0 := get (.tail _ List.mem_cons_self)
  have a : Pf Δ (q.imp q') d := h.weaken (by
    intro u m
    rcases List.mem_cons.mp m with rfl | i
    · exact List.mem_cons_self
    · exact .tail _ (.tail _ i))
  apply (ap a (ap b (get (d:=0) List.mem_cons_self))).impI.impI.enlarge
  · simp only [K,price,depth] at r s ⊢
    omega
  · omega

theorem given (a : Match (p :: Γ) q q') : Match Γ (p.imp q) (p.imp q') := by
  intro h k
  have t := h
  have u := k
  rw [depth] at t u
  obtain ⟨a₁,a₂⟩ := a (by omega) (by omega)
  simp only [depth]
  exact ⟨pad (domain a₁ h k) (by omega),pad (domain a₂ k h) (by omega)⟩

end Change

end Q5Bounds.Frontend.SetProof.Order
end
