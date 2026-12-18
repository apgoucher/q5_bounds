import Q5Bounds.Q5.Lower.Frontend.CodeGroundUse
import Q5Bounds.Q5.Lower.Frontend.CodeGreatestPairs

/-! # Using both graph equations under one assignment -/
noncomputable section
namespace Q5Bounds.Frontend.SetProof.GroundRules
open Q5Bounds.Q5.Lower
open LaverWA0
open CodeInduction
open SetArithmetic (rename)
open Force (K Pf get pad)
open Greatest.Permutation (Target operator small useGraph carryGraph)
open private Line.rename_comp from Q5Bounds.Q5.Lower.Frontend.CodeLineTheory

variable {n d : Nat} {Γ : List (HF.Formula n)} {rs : List Rule}
  {Q : HF.Formula n} {t : Target}

def pairRules (t : Target) := graph (operator t) (by decide) (small t)
def actions := pairRules .condition ++ pairRules .name

theorem Ready.usePair (h : Ready Γ rs) (i : pairRules t ⊆ rs)
    (cap : price Q + 64 ≤ K) (M T : Fin n)
    (body : Pf (Greatest.Permutation.graph t 0 M.succ T.succ :: Γ.map (rename Fin.succ))
      (rename Fin.succ Q) d) : Pf Γ Q (max 8346 d + 48) := by
  have a := h.restrict i
  exact useGraph cap (a _ (.head _)) (a _ (.tail _ (.head _))) body

/-- The name operator receives the *actual* first graph as its
parameter. The body can use both equations and both maximality laws. -/
theorem Ready.withGraphs (h : Ready Γ rs) (i : actions ⊆ rs)
    (cap : price Q + 64 ≤ K) (M S : Fin n)
    (body : ∀ {m} {Δ : List (HF.Formula m)} {f : Fin n → Fin m}, Force.extend f Γ Δ →
      ∀ F H, Pf Δ (Greatest.Permutation.graph .condition F (f M) (f S)) 0 →
        Pf Δ (Greatest.Permutation.graph .name H (f M) F) 0 → Pf Δ (rename f Q) d) :
    Pf Γ Q (max 8346 d + 96) := by
  have a : pairRules .condition ⊆ rs := fun _ j => i (List.mem_append_left _ j)
  have b : pairRules .name ⊆ rs := fun _ j => i (List.mem_append_right _ j)
  apply pad (h.usePair (d:=max 8346 d + 48) a cap M S ?_) (by omega)
  let g := Greatest.Permutation.graph .condition 0 M.succ S.succ
  let Δ := g :: Γ.map (rename Fin.succ)
  have u := Order.added g Γ
  have room : price (rename Fin.succ Q) + 64 ≤ K := by
    rw [price,GraphKit.depth_rename]
    exact cap
  apply (h.map u).usePair b room M.succ 0
  let j := Greatest.Permutation.graph .name 0 M.succ.succ 1
  have v := Order.added j Δ
  have first : Pf Δ g 0 := get List.mem_cons_self
  rw [Line.rename_comp]
  exact body (Force.comp u v) 1 0 (carryGraph v first) (get List.mem_cons_self)

end Q5Bounds.Frontend.SetProof.GroundRules
end
