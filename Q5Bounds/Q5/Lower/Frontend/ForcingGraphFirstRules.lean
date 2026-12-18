import Q5Bounds.Q5.Lower.Frontend.ForcingGraphFirstFrame

/-! # Unrestricted forcing in the calculation of the first failed length

Only reflexivity and transitivity are used here. All the formulas whose
persistence is needed start with universals followed by an implication.
No induction over the definition of atomic forcing is needed.
-/
noncomputable section
namespace Q5Bounds.Frontend.SetProof.GraphCollect.Assemble.Gap.Early.Index.DC.First
open Q5Bounds.Q5 Q5Bounds.Q5.Lower
open LaverWA0 VonNeumannArithmetic
open CodeInduction CodeInduction.ForcedFinish
open Source.Forcing Source.Forcing.Realize
open Q5Bounds.Choice.SetForcing
open SetArithmetic (rename two three)
open Force (K Pf get pad ap carry comp)
open GraphKit (depth depth_rename depth_and depth_ex)
open Hierarchy.FirstHead (renameAtomic fits room)
open private Line.rename_comp Line.rename_and Line.rename_ex
  from Q5Bounds.Q5.Lower.Frontend.CodeLineTheory
open private Line.Ground.renameEntry from Q5Bounds.Q5.Lower.Frontend.CodeForceMP

variable {n m r d e : Nat} {Γ : List (HF.Formula n)} {Δ : List (HF.Formula m)}
  {C D p q u : Fin n} {a b : HF.Formula r} {σ : Fin r → Fin n}

abbrev tr (p C D : Fin n) (σ : Fin r → Fin n) (a : HF.Formula r) :=
  atomic.translate a p C D σ

theorem carryAt {f : Fin n → Fin m} (i : Force.extend f Γ Δ)
    (h : Pf Γ (tr p C D σ a) d) : Pf Δ (tr (f p) (f C) (f D) (f ∘ σ) a) d := by
  have t := carry i h
  rwa [renameAtomic] at t

theorem priceAt (p C D : Fin n) (σ : Fin r → Fin n)
    (h : depth a ≤ 140) : price (tr p C D σ a) ≤ K := by
  apply Hierarchy.FirstHead.fits
  exact (Critical.forceDepth a p C D σ).trans (by omega)

theorem introAt (p : Fin n) (h : depth (.imp a b) ≤ 140)
    (body : ∀ {m : Nat} {Δ : List (HF.Formula m)} {f : Fin n → Fin m}, Force.extend f Γ Δ →
       ∀ q, Pf Δ (.mem q (f C)) 0 → Pf Δ (entry (f D) q (f p)) 0 →
          Pf Δ (tr q (f C) (f D) (f ∘ σ) a) 0 → Pf Δ (tr q (f C) (f D) (f ∘ σ) b) d) :
    Pf Γ (tr p C D σ (.imp a b)) (d+10) := by
  let Θ := tr 0 C.succ D.succ (Fin.succ ∘ σ) a :: entry D.succ 0 p.succ ::
    .mem 0 C.succ :: Γ.map (rename Fin.succ)
  have i : Force.extend Fin.succ Γ Θ := fun _ t => .tail _ (.tail _ (.tail _
    (List.mem_map_of_mem t)))
  have v := body i 0 (get (.tail _ (.tail _ (.head _)))) (get (.tail _ (.head _)))
    (get (.head _))
  have m := priceAt p C D σ h
  rw [tr,Atomic.translate] at m ⊢
  apply v.impI.impI.impI.allI.enlarge _ le_rfl
  simp only [tr,price,depth] at m ⊢
  omega

theorem introEvery {φ : HF.Formula (r+1)} (h : depth (.all φ) ≤ 140)
    (body : ∀ {m : Nat} {Δ : List (HF.Formula m)} {f : Fin n → Fin m}, Force.extend f Γ Δ →
       ∀ x, Pf Δ (tr (f p) (f C) (f D) (Fin.cases x (f ∘ σ)) φ) d) :
    Pf Γ (tr p C D σ (.all φ)) (d+4) := by
  have i : Force.extend Fin.succ Γ (Γ.map (rename Fin.succ)) :=
    fun _ t => List.mem_map_of_mem t
  exact (body i 0).allI.enlarge (max_le le_rfl (priceAt _ _ _ _ h)) le_rfl

theorem applyAt {j k : Nat} (h : depth (.imp a b) ≤ 140)
    (l : Pf Γ (tr p C D σ (.imp a b)) d) (v : Pf Γ (.mem q C) j)
    (w : Pf Γ (entry D q p) k) (x : Pf Γ (tr q C D σ a) e) :
    Pf Γ (tr q C D σ b) (max (max (max d j) k) e+5) := by
  have g := priceAt p C D σ h
  rw [tr,Atomic.translate] at l g
  have t := l.allE q
  simp only [rename,renameAtomic,show atSlot q ∘ (Fin.succ ∘ σ) = σ by rfl] at t
  exact (((t.mp v).mp w).mp x).enlarge (by omega) (by omega)

theorem everyAt {φ : HF.Formula (r+1)} (h : depth (.all φ) ≤ 140)
    (l : Pf Γ (tr p C D σ (.all φ)) d) (x : Fin n) :
    Pf Γ (tr p C D (Fin.cases x σ) φ) (d+2) := by
  have g := priceAt p C D σ h
  rw [tr,Atomic.translate] at l g
  have t := l.allE x
  rw [renameAtomic,show atSlot x ∘ Fin.cases 0 (Fin.succ ∘ σ) = Fin.cases x σ from
    funext (Fin.cases rfl fun _ => rfl)] at t
  exact t.enlarge (max_le le_rfl g) le_rfl

abbrev cost := 2^245

structure Chain (Γ : List (HF.Formula n)) (C D : Fin n) : Prop where
  refl {m : Nat} {Δ : List (HF.Formula m)} {f : Fin n → Fin m} (i : Force.extend f Γ Δ)
    {x : Fin m} (h : Pf Δ (.mem x (f C)) 0) : Pf Δ (entry (f D) x x) cost
  trans {m : Nat} {Δ : List (HF.Formula m)} {f : Fin n → Fin m} (i : Force.extend f Γ Δ)
    {x y z : Fin m} (hx : Pf Δ (.mem x (f C)) 0) (hy : Pf Δ (.mem y (f C)) 0)
    (hz : Pf Δ (.mem z (f C)) 0)
    (l : Pf Δ (entry (f D) z y) 0) (r : Pf Δ (entry (f D) y x) cost) :
    Pf Δ (entry (f D) z x) (cost+10)

theorem Chain.map {f : Fin n → Fin m} (l : Chain Γ C D) (i : Force.extend f Γ Δ) :
    Chain Δ (f C) (f D) where
  refl j := l.refl (comp i j)
  trans j := l.trans (comp i j)

theorem ofOrder {N : Fin n} (h : Force.Preorder Γ ⟨C,D,N⟩) : Chain Γ C D where
  refl i _ hx := pad (ap ((h.later i).refl _) hx) (by decide)
  trans i _ _ _ hx hy hz l r :=
    pad (ap (ap (ap (ap (ap ((h.later i).trans _ _ _) hx) hy) hz) l) r) (by decide)

inductive Guarded : {r : Nat} → HF.Formula r → Prop where
  | arrow {r : Nat} {a b : HF.Formula r} : Guarded (.imp a b)
  | every {r : Nat} {a : HF.Formula (r+1)} : Guarded a → Guarded (.all a)

/-- Persistence with no condition on the internal content of implications. -/
theorem down (l : Chain Γ C D) (g : Guarded a) (small : depth a ≤ 140)
    (hp : Pf Γ (.mem p C) 0) (hq : Pf Γ (.mem q C) 0)
    (e : Pf Γ (entry D q p) 0) (h : Pf Γ (tr p C D σ a) d) :
    Pf Γ (tr q C D σ a) (max d cost + 10 * depth a + 28) := by
  induction g generalizing n d with
  | @arrow r a b =>
    have step : Pf Γ (tr q C D σ (.imp a b)) (max d cost + 15 + 10) := by
      apply introAt _ small
      intro m Δ f i u hu uq a₁
      have t := l.trans i (carry i hp) (carry i hq) hu uq (pad (carry i e) (Nat.zero_le _))
      exact pad (applyAt small (carryAt i h) hu t a₁) (by omega)
    exact pad step (by omega)
  | @every r a ga ih =>
    have step : Pf Γ (tr q C D σ (.all a)) (max (d+2) cost + 10 * depth a + 28 + 4) := by
      apply introEvery small
      intro m Δ f i x
      exact ih (l.map i) (by rw [depth] at small; omega) (carry i hp) (carry i hq)
        (carry i e) (everyAt small (carryAt i h) x)
    exact pad step (by rw [depth]; omega)

end Q5Bounds.Frontend.SetProof.GraphCollect.Assemble.Gap.Early.Index.DC.First
end

