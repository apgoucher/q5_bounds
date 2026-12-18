import Q5Bounds.Q5.Lower.Frontend.CodeRowOpen

/-! # Three inference cases for the ordinary verifier

Each test is a formula of the pure set language. Opening witnesses
keeps the earlier-line assumption and the ambient decoder fixed.
-/
noncomputable section
namespace Q5Bounds.Frontend.SetProof
open Q5Bounds.Q5.Lower
open LaverWA0 VonNeumannArithmetic
open Q5Bounds.Choice.SetForcing
open CodeInduction
open Source.Forcing Source.Forcing.Arithmetic.Test
open SetArithmetic (rename two three)
open GraphKit (depth depth_and depth_rename)
open private Line.rename_and Line.rename_comp from Q5Bounds.Q5.Lower.Frontend.CodeLineTheory

variable {n m d : Nat} {Γ : List (HF.Formula n)} {s : Fin 6 → Fin n}
open private renameId from Q5Bounds.Q5.Lower.Frontend.CodeSetBlock

namespace Children
open GraphKit (depth_ex)
variable {a σ : Fin n} {b : Nat}

theorem answerDepth (s : Fin 6 → Fin n) (a σ : Fin n) :
    depth (answer s a σ) ≤ 800 := by
  rw [answer,depth_rename]
  decide +kernel

structure Solves (s : Fin 6 → Fin n) (a σ : Fin n) (p : HF.Formula n) (b d : Nat) : Prop where
  bound : depth p ≤ b
  run {Γ : List (HF.Formula n)} : Frame Γ s → p ∈ Γ → D Γ (answer s a σ) d

theorem Solves.bind {p : HF.Formula (n+1)}
    (h : Solves (Fin.succ ∘ s) a.succ σ.succ p b d) (small : b ≤ 2000) :
    Solves s a σ (ex p) (b+3) (d+48) := by
  have hb := h.bound
  constructor
  · rw [depth_ex]
    omega
  · intro Γ f i
    have inc : Force.extend Fin.succ Γ (p :: Γ.map (rename Fin.succ)) :=
      fun _ j => .tail _ (List.mem_map_of_mem j)
    have k : D (p :: Γ.map (rename Fin.succ)) (rename Fin.succ (answer s a σ)) d := by
      rw [answer,Line.rename_comp,Decoder.four_map]
      exact h.run (f.map inc) List.mem_cons_self
    have z : D Γ (ex p) 0 := (Deriv.hyp i).enlarge (Nat.zero_le _) le_rfl
    have hd := answerDepth s a σ
    have low {v : HF.Formula n} (bound : depth v ≤ 800) : price v + 64 ≤ cap := by
      unfold price cap
      omega
    exact (z.exE (q:=answer s a σ) k (by rw [price,depth_ex,cap]; omega)
      (low hd)).enlarge le_rfl (by omega)

theorem Solves.arrow {p : HF.Formula n} (h : Solves s a σ p b d)
    (f : Frame Γ s) (small : b ≤ 2000) :
    D Γ (p.imp (answer s a σ)) (d+2) := by
  have inc : Force.extend id Γ (p :: Γ) := by
    intro z i
    rw [renameId]
    exact .tail _ i
  have u : D (p :: Γ) (answer s a σ) d := h.run (f.map inc) List.mem_cons_self
  refine u.impI.enlarge ?_ le_rfl
  have hd := answerDepth s a σ
  have hb := h.bound
  have low {v : HF.Formula n} (bound : depth v ≤ 800) : max cap (price (p.imp v)) ≤ cap := by
    simp only [price,cap,depth]
    omega
  exact low hd

private theorem separate {x y z : HF.Formula n}
    (t : D Γ (andF x (andF y z)) d) (small : depth (andF x (andF y z)) ≤ 1000) :
    D Γ x (d+48) ∧ D Γ y (d+48) ∧ D Γ z (d+48) ∧ depth z ≤ 1000 := by
  have r : price (andF x (andF y z)) ≤ cap ∧ price (andF y z) ≤ cap ∧ depth z ≤ 1000 := by
    simp only [price,depth_and,cap] at small ⊢
    omega
  have u := t.right r.1
  exact ⟨(t.left r.1).enlarge le_rfl (by omega), u.left r.2.1, u.right r.2.1, r.2.2⟩

private theorem appDepth {u v x y z : HF.Formula n} (l r i : Fin n)
    (hu : depth u ≤ 800) (hv : depth v ≤ 800)
    (hx : depth x ≤ 800) (hy : depth y ≤ 800) (hz : depth z ≤ 800) :
    depth (andF (.mem l i) (andF (.mem r i) (andF u (andF v (x.imp (y.imp z)))))) ≤ 1000 := by
  simp only [depth_and,depth]
  omega

def appBody (s : Fin 6 → Fin n) (a σ l r b f : Fin n) :=
  andF (.mem l (s 0)) (andF (.mem r (s 0)) (andF (active s l b σ)
    (andF (active s r f σ) ((answer s f σ).imp ((answer s b σ).imp (answer s a σ))))))

theorem appAt (s : Fin 6 → Fin n) (a σ l r b f : Fin n) :
    Solves s a σ (appBody s a σ l r b f) 1000 147 := by
  have small : depth (appBody s a σ l r b f) ≤ 1000 := by
    exact appDepth l r (s 0) (activeDepth s l b σ) (activeDepth s r f σ)
      (answerDepth s f σ) (answerDepth s b σ) (answerDepth s a σ)
  refine ⟨small, ?_⟩
  intro Γ g i
  have t : D Γ (appBody s a σ l r b f) 0 := (Deriv.hyp i).enlarge (Nat.zero_le _) le_rfl
  obtain ⟨hl,hr,w,hw⟩ := separate t small
  obtain ⟨u,v,c,_⟩ := separate w hw
  exact g.application (d:=96) (hl.enlarge le_rfl (by decide)) (hr.enlarge le_rfl (by decide)) u v c

private theorem transferDepth {u x y : HF.Formula n} (l i : Fin n)
    (hu : depth u ≤ 900) (hx : depth x ≤ 900) (hy : depth y ≤ 800) :
    depth (andF (.mem l i) (andF u (x.imp y))) ≤ 1000 := by
  simp only [depth_and,depth]
  omega

def shiftBody (s : Fin 6 → Fin n) (a σ l b τ : Fin n) :=
  andF (.mem l (s 0)) (andF (active s l b τ) ((answer s b τ).imp (answer s a σ)))

theorem shiftAt (s : Fin 6 → Fin n) (a σ l b τ : Fin n) :
    Solves s a σ (shiftBody s a σ l b τ) 1000 98 := by
  have small : depth (shiftBody s a σ l b τ) ≤ 1000 := by
    exact transferDepth l (s 0) ((activeDepth s l b τ).trans (by decide))
      ((answerDepth s b τ).trans (by decide)) (answerDepth s a σ)
  refine ⟨small, ?_⟩
  intro Γ g i
  have t : D Γ (shiftBody s a σ l b τ) 0 := (Deriv.hyp i).enlarge (Nat.zero_le _) le_rfl
  obtain ⟨hl,u,c,_⟩ := separate t small
  exact g.substitution hl u c

def moreAt (s : Fin 6 → Fin n) (l b σ : Fin n) : HF.Formula n :=
  .all (.imp (member s) (.all (.imp (more σ) (active (lift ∘ s) (lift l) (lift b) 0))))

def genBody (s : Fin 6 → Fin n) (a σ l b : Fin n) :=
  andF (.mem l (s 0)) (andF (moreAt s l b σ) ((allAt s b σ).imp (answer s a σ)))

private theorem openGuard {p q : HF.Formula (n+1)}
    (h : D Γ (.all (.imp p q)) d) (hd : depth (.all (.imp p q)) ≤ 1000) :
    D (p :: Γ.map (rename Fin.succ)) q (d+3) := by
  have x := h.fresh.weaken (Θ:=p :: Γ.map (rename Fin.succ)) (fun _ i => .tail _ i)
  apply (x.mp (.hyp List.mem_cons_self)).enlarge
  · unfold price cap
    omega
  · omega

private theorem guardedDepth {p : HF.Formula (n+1)} {q x : HF.Formula (n+2)}
    (hp : depth p ≤ 800) (hq : depth q ≤ 800) (hx : depth x ≤ 800) :
    depth (.all (.imp p (.all (.imp q x)))) ≤ 900 ∧ depth (.all (.imp q x)) ≤ 1000 := by
  simp only [depth]
  omega

theorem genAt (s : Fin 6 → Fin n) (a σ l b : Fin n) :
    Solves s a σ (genBody s a σ l b) 1000 116 := by
  have o : depth (more σ) ≤ 800 := of_decide_eq_true rfl
  have m : depth (member s) ≤ 800 := of_decide_eq_true rfl
  have u₀ := guardedDepth m o (activeDepth (lift ∘ s) (lift l) (lift b) 0)
  have v₀ := guardedDepth m o (answerDepth (lift ∘ s) (lift b) 0)
  have small : depth (genBody s a σ l b) ≤ 1000 :=
    transferDepth l (s 0) u₀.1 v₀.1 (answerDepth s a σ)
  refine ⟨small, ?_⟩
  intro Γ g i
  have t : D Γ (genBody s a σ l b) 0 := (Deriv.hyp i).enlarge (Nat.zero_le _) le_rfl
  obtain ⟨hl,u,c,_⟩ := separate t small
  have x := openGuard u (u₀.1.trans (by decide))
  have y := openGuard x u₀.2
  exact g.generalisation (d:=54) (hl.enlarge le_rfl (by decide)) y (c.enlarge le_rfl (by decide))

def appCase (s : Fin 6 → Fin n) (a σ : Fin n) : HF.Formula n :=
  ex (ex (ex (ex (appBody (lift ∘ lift ∘ s) (lift (lift a)) (lift (lift σ)) 3 2 1 0))))

def shiftCase (s : Fin 6 → Fin n) (a σ : Fin n) : HF.Formula n :=
  ex (ex (ex (shiftBody (Fin.succ ∘ lift ∘ s) (lift a).succ (lift σ).succ 2 1 0)))

def genCase (s : Fin 6 → Fin n) (a σ : Fin n) : HF.Formula n :=
  ex (ex (genBody (lift ∘ s) (lift a) (lift σ) 1 0))

theorem appRule (s : Fin 6 → Fin n) (a σ : Fin n) :
    Solves s a σ (appCase s a σ) 1012 339 := by
  unfold appCase
  refine Solves.bind (b:=1009) (d:=291) ?_ (by decide)
  refine Solves.bind (b:=1006) (d:=243) ?_ (by decide)
  refine Solves.bind (b:=1003) (d:=195) ?_ (by decide)
  refine Solves.bind (b:=1000) (d:=147) ?_ (by decide)
  exact appAt _ _ _ 3 2 1 0

theorem shiftRule (s : Fin 6 → Fin n) (a σ : Fin n) :
    Solves s a σ (shiftCase s a σ) 1009 242 := by
  unfold shiftCase
  refine Solves.bind (b:=1006) (d:=194) ?_ (by decide)
  refine Solves.bind (b:=1003) (d:=146) ?_ (by decide)
  refine Solves.bind (b:=1000) (d:=98) ?_ (by decide)
  exact shiftAt _ _ _ 2 1 0

theorem genRule (s : Fin 6 → Fin n) (a σ : Fin n) :
    Solves s a σ (genCase s a σ) 1006 212 := by
  unfold genCase
  refine Solves.bind (b:=1003) (d:=164) ?_ (by decide)
  refine Solves.bind (b:=1000) (d:=116) ?_ (by decide)
  exact genAt _ _ _ 1 0

end Children
end Q5Bounds.Frontend.SetProof
end
