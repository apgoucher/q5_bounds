import Q5Bounds.Q5.Lower.Frontend.CodeSearchTypeStep

/-! # Passing an induction hypothesis into a short translated proof

The proof receiving the hypothesis is translated first. At the same
condition a single application costs five above the larger height. -/
noncomputable section
namespace Q5Bounds.Frontend.SetProof.Search.Reflection.NumberLaws
open Q5Bounds.Q5.Lower
open LaverWA0 VonNeumannArithmetic
open Force
variable {n : Nat} {Γ : List (HF.Formula n)} {w : Site n} {p : Fin n}
open CodeInduction
open GraphKit (depth depth_rename depth_and depth_ex)
open SetArithmetic (rename two three)
open private Line.rename_comp Line.rename_and Line.rename_ex from Q5Bounds.Q5.Lower.Frontend.CodeLineTheory
variable {m r d : Nat} {Δ : List (HF.Formula m)}

open private Force.trRename from Q5Bounds.Q5.Lower.Frontend.CodeSetForceProof
attribute [local irreducible] Force.tr

variable {σ τ : Fin r → Fin n} {a b : HF.Formula r} {e : Nat}

structure State (Γ : List (HF.Formula n)) (w : Site n)
    (σ τ : Fin r → Fin n) : Prop where
  plain : Ground Γ
  translated : ∀ p, Pf Γ (Force.valid w p) T → Forced Γ w p
  site : Laws Γ w
  live : ∀ i, Pf Γ (named w (τ i)) T
  num : ∀ i, Pf Γ (number (σ i)) (80*T)
  checked : ∀ p, Pf Γ (Force.valid w p) T → ∀ i, Pf Γ (tr w p τ (number i)) (80*T)

structure Both (Γ : List (HF.Formula n)) (w : Site n)
    (σ τ : Fin r → Fin n) (a : HF.Formula r) (d : Nat) : Prop where
  plain : Pf Γ (rename σ a) d
  translated : ∀ p, Pf Γ (Force.valid w p) T → Pf Γ (tr w p τ a) d

theorem Both.pad (x : Both Γ w σ τ a d) (j : d ≤ e) :
    Both Γ w σ τ a e := ⟨Force.pad x.plain j, fun p v => Force.pad (x.translated p v) j⟩

variable (s : State Γ w σ τ)
include s

theorem applyAt (x : Both Γ w σ τ (.imp a b) d) (y : Both Γ w σ τ a e)
    (u : depth (.imp a b) ≤ B+4) (v : T+1 ≤ e) :
    Both Γ w σ τ b (max d e+5) :=
  ⟨pad (ap x.plain y.plain) (by omega),fun p t => Force.mp u (x.translated p t)
    (pad t (by omega)) (pad (Force.self s.site t) v) (y.translated p t)⟩

theorem replay {law : HF.Formula 0} (l : depth law ≤ cap)
    (g : Pf Γ (Order.closed n law) (80*T))
    (f : ∀ p, Pf Γ (Force.valid w p) T → Pf Γ (tr w p Fin.elim0 law) (80*T))
    (a₀ : Step r law a) : Both Γ w σ τ a (83*T) := by
  constructor
  · apply pad (d:=80*T+256) _ (by decide)
    apply a₀.supply (f:=σ) (by decide)
    intro x hx
    obtain rfl := List.mem_singleton.mp hx
    rw [Order.closed,Line.rename_comp,
      show σ ∘ Fin.elim0 = (Fin.elim0 : Fin 0 → Fin n) from funext (fun i => i.elim0)]
    exact g
  · intro p vp
    have small : ∀ u ∈ [Order.closed r law], depth u ≤ cap := by
      intro x hx
      obtain rfl := List.mem_singleton.mp hx
      rw [Order.closed,depth_rename]
      exact l
    have facts : ∀ u ∈ [Order.closed r law], Pf Γ (tr w p τ u) (82*T) := by
      intro x hx
      obtain rfl := List.mem_singleton.mp hx
      rw [Order.closed,Force.trRename,
        show τ ∘ Fin.elim0 = (Fin.elim0 : Fin 0 → Fin n) from funext (fun i => i.elim0)]
      exact pad (f p vp) (by decide)
    exact pad (forceFromBound (cap:=cap) (base:=82*T) (by decide) (by decide)
      (persistBound (by decide) (by decide)) (dneBound (by decide) (by decide))
      a₀ le_rfl small s.site vp s.live facts le_rfl) (by decide)

end Q5Bounds.Frontend.SetProof.Search.Reflection.NumberLaws
end
