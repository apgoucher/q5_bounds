import Q5Bounds.Q5.Lower.Frontend.CodeTransposeMoveEarlier
import Q5Bounds.Q5.Lower.Frontend.CodeTransposeMoveInsert

/-! # Appending one pair preserves the earlier entries

All old entries carry forward by inclusion. In the reverse direction,
any entry not already present has the newly adjoined key. The supplied
exclusion rules out precisely this case below x.
-/
noncomputable section
namespace Q5Bounds.Frontend.SetProof.Greatest.Permutation.Mixed
open Q5Bounds.Q5.Lower
open LaverWA0 VonNeumannArithmetic
open Force (Pf K get pad carry comp)
open SetArithmetic (rename)
open GraphKit (depth)
open Order.Compose (Hit Goal done)
open GuardRewrite (Bi)
variable {n m : Nat} {Γ : List (HF.Formula n)} {Δ : List (HF.Formula m)}
    {f : Fin n → Fin m} {G E i j β : Fin n}

variable {D x : Fin n}

theorem Inserted.includes (z : Inserted Γ G i j D) (x : Fin n) : BelowEntries Γ G D x := by
  intro m Δ f h a w _ e
  exact pad ((z.map h).old e) (by decide)

theorem Inserted.before (z : Inserted Γ G i j D)
    (free : ∀ {m} {Δ : List (HF.Formula m)} {f : Fin n → Fin m}, Force.extend f Γ Δ →
      ∀ a, Pf Δ (.mem a (f x)) 0 → Pf Δ (.eq a (f i)) 24 → Pf Δ .bot 20000) :
    BelowEntries Γ D G x := by
  intro m Δ f h a w ax e
  let A := entry (f G) a w
  let B := andF (.eq a (f i)) (.eq w (f j))
  have k := (z.map h).invert e
  have v : Hit Δ (orF A B) 1800 := ⟨k,of_decide_eq_true rfl⟩
  have l : Pf (A :: Δ) A 0 := get List.mem_cons_self
  have r : Pf (B :: Δ) B 0 := get List.mem_cons_self
  have t := comp h (Force.addContext Δ B)
  have bad := free t a (Order.extra B ax) (r.left (of_decide_eq_true rfl))
  have u : Pf (B :: Δ) A 20010 := Switch.fromFalse bad (of_decide_eq_true rfl)
  exact pad (Decide.Graph.casesOr v (of_decide_eq_true rfl) l u) (by decide)

end Q5Bounds.Frontend.SetProof.Greatest.Permutation.Mixed
end
