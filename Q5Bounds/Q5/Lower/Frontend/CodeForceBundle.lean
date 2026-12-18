import Q5Bounds.Q5.Lower.Frontend.CodeSetSupply
import Q5Bounds.Q5.Lower.Frontend.CodeSetForceLogic

/-! # Citing a finite list of facts at one forcing condition

A bundle fixes the site, condition and assignment once. Its scope adds the
actual translated formulas to the ambient hypotheses. They can be cited at
height zero as often as needed. Simultaneous substitution costs the common
height once. When both sides fit the implication price, successive cuts
instead cost at most three steps per fact over the larger height.
-/
noncomputable section
namespace Q5Bounds.Frontend.SetProof.Force
open Q5Bounds.Q5.Lower
open LaverWA0
open SetArithmetic (rename)
open GraphKit (depth)
open private renameId from Q5Bounds.Q5.Lower.Frontend.CodeSetBlock
open private CodeInduction.Line.Ground.depth_bound from Q5Bounds.Q5.Lower.Frontend.CodeLineGround

variable {n m r h d e k : Nat} {Γ : List (HF.Formula n)} {Δ : List (HF.Formula m)}
    {w : Site n} {p : Fin n} {ρ : Fin r → Fin n} {tests more : List (HF.Formula r)}
    {X : HF.Formula n} {f : Fin n → Fin m}

structure Bundle (Γ : List (HF.Formula n)) (w : Site n) (p : Fin n)
    (ρ : Fin r → Fin n) (tests : List (HF.Formula r)) (h : Nat) : Prop where
  lookup : ∀ a ∈ tests, Pf Γ (tr w p ρ a) h

namespace Bundle

def scope (Γ : List (HF.Formula n)) (w : Site n) (p : Fin n)
    (ρ : Fin r → Fin n) (tests : List (HF.Formula r)) : List (HF.Formula n) :=
  tests.map (tr w p ρ) ++ Γ

theorem enter (Γ : List (HF.Formula n)) (w : Site n) (p : Fin n)
    (ρ : Fin r → Fin n) (tests : List (HF.Formula r)) :
    extend id Γ (scope Γ w p ρ tests) := by
  intro a i
  rw [renameId]
  exact List.mem_append_right _ i

theorem assumptions (Γ : List (HF.Formula n)) (w : Site n) (p : Fin n)
    (ρ : Fin r → Fin n) (tests : List (HF.Formula r)) :
    Bundle (scope Γ w p ρ tests) w p ρ tests 0 :=
  ⟨fun _ i => get (List.mem_append_left _ (List.mem_map_of_mem (f:=tr w p ρ) i))⟩

theorem atIndex (b : Bundle Γ w p ρ tests h) (i : Fin tests.length) :
    Pf Γ (tr w p ρ (tests.get i)) h := b.lookup _ (List.get_mem tests i)

theorem append (b : Bundle Γ w p ρ tests h) (c : Bundle Γ w p ρ more e) :
    Bundle Γ w p ρ (tests ++ more) (max h e) := by
  constructor
  intro a i
  rcases List.mem_append.mp i with j | j
  · exact pad (b.lookup _ j) (le_max_left _ _)
  exact pad (c.lookup _ j) (le_max_right _ _)

theorem map (b : Bundle Γ w p ρ tests h) (i : extend f Γ Δ) :
    Bundle Δ (w.map f) (f p) (f ∘ ρ) tests h :=
  ⟨fun _ j => carryTr i (b.lookup _ j)⟩

theorem scopeMap (i : extend f Γ Δ) :
    extend f (scope Γ w p ρ tests) (scope Δ (w.map f) (f p) (f ∘ ρ) tests) := by
  intro z hz
  rcases List.mem_append.mp hz with j | j
  · obtain ⟨u,hu,rfl⟩ := List.mem_map.mp j
    rw [tr,CodeInduction.Line.Ground.renameTranslate]
    exact List.mem_append_left _
      (List.mem_map_of_mem (f:=tr (w.map f) (f p) (f ∘ ρ)) hu)
  exact List.mem_append_right _ (i _ j)

/-- Discharge all citations with a single height charge, without a depth condition. -/
theorem cite (b : Bundle Γ w p ρ tests h) (body : Pf (scope Γ w p ρ tests) X d) :
    Pf Γ X (h+d) := by
  apply body.supplyAll le_rfl
  intro z hz
  rcases List.mem_append.mp hz with j | j
  · obtain ⟨u,hu,rfl⟩ := List.mem_map.mp j
    exact b.lookup _ hu
  exact get j

theorem useFacts (b : Bundle Γ w p ρ tests h)
    (go : ∀ {Θ : List (HF.Formula n)}, extend id Γ Θ → Bundle Θ w p ρ tests 0 → Pf Θ X d) :
    Pf Γ X (h+d) := b.cite (go (enter Γ w p ρ tests) (assumptions Γ w p ρ tests))

theorem through (b : Bundle Γ w p ρ tests h)
    (body : Bundle (scope Γ w p ρ tests) w p ρ more d) :
    Bundle Γ w p ρ more (h+d) :=
  ⟨fun a i => b.cite (body.lookup a i)⟩

/-- A short body can be replayed below a much larger common height. -/
theorem cuts (b : Bundle Γ w p ρ tests h)
    (small : ∀ a ∈ tests, depth a ≤ B) (bound : depth X ≤ 2^253)
    (body : Pf (scope Γ w p ρ tests) X d) :
    Pf Γ X (max h d + 3*tests.length) := by
  induction tests generalizing d with
  | nil => exact pad body (by simp)
  | cons a rest ih =>
    have bs : Bundle Γ w p ρ rest h := ⟨fun z i => b.lookup z (.tail _ i)⟩
    have c : Pf (scope Γ w p ρ rest) (tr w p ρ a) h :=
      (b.lookup a List.mem_cons_self).weaken (fun _ i => List.mem_append_right _ i)
    have t : depth (tr w p ρ a) ≤ 86+4*depth a :=
      CodeInduction.Line.Ground.depth_bound a p w.carrier w.order w.names ρ
    have s := small a List.mem_cons_self
    have u : Pf (scope Γ w p ρ rest) X (max h d+3) := by
      apply (c.cut body).enlarge _ (by omega)
      simp only [price,depth,K]
      unfold B at s
      omega
    exact pad (ih bs (fun z i => small z (.tail _ i)) u) (by rw [List.length_cons]; omega)

/-- Keep the receipts for the common condition and all slots with their tests. -/
structure Ready (Γ : List (HF.Formula n)) (w : Site n) (p : Fin n)
    (ρ : Fin r → Fin n) (tests : List (HF.Formula r)) (h : Nat) : Prop
    extends Bundle Γ w p ρ tests h where
  live : Pf Γ (valid w p) T
  names : ∀ i, Pf Γ (named w (ρ i)) T

theorem Ready.map (b : Ready Γ w p ρ tests h) (i : extend f Γ Δ) :
    Ready Δ (w.map f) (f p) (f ∘ ρ) tests h :=
  ⟨b.toBundle.map i, carryValid i b.live, fun j => carry i (b.names j)⟩

theorem Ready.inScope (b : Ready Γ w p ρ tests h) :
    Ready (scope Γ w p ρ tests) w p ρ tests 0 :=
  ⟨assumptions Γ w p ρ tests, b.live.weaken (fun _ i => List.mem_append_right _ i),
    fun j => (b.names j).weaken (fun _ i => List.mem_append_right _ i)⟩

theorem Ready.force {φ : HF.Formula r} (b : Ready Γ w p ρ tests h)
    (a : Deriv tests φ k d) (room : k ≤ 4*2^220)
    (hyps : ∀ u ∈ tests, depth u ≤ 2^220) (laws : Laws Γ w) (large : 2*T ≤ h) :
    Pf Γ (tr w p ρ φ) (h+20*d) :=
  forceEquation a room hyps laws b.live b.names b.lookup large

end Bundle
end Q5Bounds.Frontend.SetProof.Force
end
