import Q5Bounds.Q5.Lower.Frontend.CodeSetEq
import Q5Bounds.Q5.Lower.Frontend.CodeSetBase

/-! # Eliminating and introducing the two inclusions -/
noncomputable section
namespace Q5Bounds.Frontend.SetProof.Atoms
open Q5Bounds.Q5.Lower
open LaverWA0 VonNeumannArithmetic
open Q5Bounds.Choice.SetForcing
open CodeInduction Force
open SetArithmetic (rename two)
open GraphKit (depth depth_and)
open private Line.rename_and from Q5Bounds.Q5.Lower.Frontend.CodeLineTheory
open private extension from Q5Bounds.Q5.Lower.Frontend.CodeSetAtoms

variable {n m d e : Nat} {Γ : List (HF.Formula n)} {Δ : List (HF.Formula m)}
    {w : Site n} {p q x y z : Fin n} {f : Fin n → Fin m}

namespace EqLogic

open private renameId from Q5Bounds.Q5.Lower.Frontend.CodeSetBlock
open private Line.Ground.depth_bound from Q5Bounds.Q5.Lower.Frontend.CodeLineGround

theorem keep {Δ : List (HF.Formula n)} (h : ∀ u ∈ Γ, u ∈ Δ) : Force.extend id Γ Δ := by
  intro u i
  rw [renameId]
  exact h u i

theorem Expansion.here (h : Expansion Γ w) (p x y : Fin n) :
    Pf Γ (equation w p x y) (2^240) := h (keep fun _ i => i) p x y

theorem edgeDepth (w : Site n) (p q : Fin n) : depth (edge w p q) = 24 := rfl

theorem eqDepth (w : Site n) (p x y : Fin n) : depth (eqAt w p x y) ≤ 86 :=
  Line.Ground.depth_bound (.eq 0 1 : HF.Formula 2) p w.carrier w.order w.names (two x y)

theorem activeDepth (w : Site n) (p x y : Fin n) : depth (active w p x y) ≤ 86 :=
  of_decide_eq_true rfl

theorem childDepth (w : Site n) (p x y : Fin n) : depth (children w p x y) ≤ 88 := by
  have h : depth (memAt (w.map Fin.succ) p.succ 0 y.succ) ≤ 86 :=
    Line.Ground.depth_bound (.mem 0 1 : HF.Formula 2) p.succ w.carrier.succ w.order.succ w.names.succ (two 0 y.succ)
  exact Nat.succ_le_succ (Nat.succ_le_succ (max_le (activeDepth _ _ _ _) h))

theorem inclDepth (w : Site n) (p x y : Fin n) : depth (included w p x y) ≤ 91 := by
  have h := childDepth (w.map Fin.succ) 0 x.succ y.succ
  simp only [included,valid,depth,edgeDepth]
  omega

private theorem bothCap (w : Site n) (p x y : Fin n) : price (bothSides w p x y) ≤ K := by
  have a := inclDepth w p x y
  have b := inclDepth w p y x
  rw [price,bothSides,depth_and]
  unfold K
  omega

private theorem lawCap (w : Site n) (p x y : Fin n) :
    price (andF ((eqAt w p x y).imp (bothSides w p x y))
      ((bothSides w p x y).imp (eqAt w p x y))) ≤ K := by
  have a := inclDepth w p x y
  have b := inclDepth w p y x
  have c := eqDepth w p x y
  simp only [price,bothSides,depth_and,depth,K]
  omega

abbrev H := 2^240+100

theorem split (law : Expansion Γ w) (v : Pf Γ (valid w p) 512)
    (h : Pf Γ (eqAt w p x y) 512) :
    Pf Γ (included w p x y) H ∧ Pf Γ (included w p y x) H := by
  have s := ap ((ap (law.here p x y) v).left (lawCap _ _ _ _)) h
  exact ⟨pad (s.left (bothCap _ _ _ _)) (by decide),pad (s.right (bothCap _ _ _ _)) (by decide)⟩

theorem merge (law : Expansion Γ w) (v : Pf Γ (valid w p) 512)
    (l : Pf Γ (included w p x y) (2^241))
    (r : Pf Γ (included w p y x) (2^241)) : Pf Γ (eqAt w p x y) (2^241+30) :=
  pad (ap ((ap (law.here p x y) v).right (lawCap _ _ _ _))
    (l.andI r (bothCap _ _ _ _))) (by decide)

theorem atLower (h : Pf Γ (included w p x y) H)
    (v : Pf Γ (valid w q) 512) (qp : Pf Γ (edge w q p) (2^239)) :
    Pf Γ (children w q x y) (H+4) := by
  have r : price (included w p x y) ≤ K := by
    have b := inclDepth w p x y
    rw [price,K]
    omega
  have a := (h.allE q).enlarge (max_le le_rfl r) le_rfl
  rw [rename,rename,renChildren] at a
  exact pad (ap (ap a v) qp) (by decide)

theorem atChild (h : Pf Γ (children w q x y) (H+4))
    (act : Pf Γ (active w q z x) (2^240)) : Pf Γ (memAt w q z y) (H+7) := by
  have r : price (children w q x y) ≤ K := by
    have b := childDepth w q x y
    rw [price,K]
    omega
  have a := (h.allE z).enlarge (max_le le_rfl r) le_rfl
  rw [rename,renMem] at a
  exact pad (ap a act) (by decide)

def lower (Γ : List (HF.Formula n)) (w : Site n) (p : Fin n) :=
  edge (w.map Fin.succ) 0 p.succ :: valid (w.map Fin.succ) 0 :: Γ.map (rename Fin.succ)

theorem liftLower (Γ : List (HF.Formula n)) (w : Site n) (p : Fin n) :
    Force.extend Fin.succ Γ (lower Γ w p) :=
  fun _ hu => .tail _ (.tail _ (List.mem_map_of_mem hu))

theorem introLower (h : Pf (lower Γ w p)
    (children (w.map Fin.succ) 0 x.succ y.succ) d) :
    Pf Γ (included w p x y) (d+8) := by
  have b := childDepth (w.map Fin.succ) 0 x.succ y.succ
  apply h.impI.impI.allI.enlarge _ le_rfl
  simp only [price,depth,edgeDepth,valid,K]
  omega

def selectChild (Γ : List (HF.Formula n)) (w : Site n) (p x : Fin n) :=
  active (w.map Fin.succ) p.succ 0 x.succ :: Γ.map (rename Fin.succ)

theorem liftChild (Γ : List (HF.Formula n)) (w : Site n) (p x : Fin n) :
    Force.extend Fin.succ Γ (selectChild Γ w p x) :=
  fun _ hu => .tail _ (List.mem_map_of_mem hu)

theorem introChild (h : Pf (selectChild Γ w q x)
    (memAt (w.map Fin.succ) q.succ 0 y.succ) d) :
    Pf Γ (children w q x y) (d+6) := by
  have b := childDepth w q x y
  apply h.impI.allI.enlarge _ le_rfl
  simp only [children,price,depth,K] at b ⊢
  omega

end EqLogic
end Q5Bounds.Frontend.SetProof.Atoms
end
