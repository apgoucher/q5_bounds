import Q5Bounds.Q5.Lower.Frontend.CodeSiteNumericAdjoinBase
import Q5Bounds.Q5.Lower.Frontend.CodeSiteNumericPolicy

/-! # A one-row justification under arbitrary future assignments

The new parent is always tested in S. All its required child entries
are in W. Both the old table and the singleton travel under the same
renaming while guards and quantifiers are introduced.
-/
noncomputable section
namespace Q5Bounds.Frontend.SetProof.Prepared.Comparison.Root.Proof.Scan
open Q5Bounds.Q5.Lower
open LaverWA0 VonNeumannArithmetic CodeInduction
open SetArithmetic (rename)
open GraphKit (depth depth_rename depth_and)
open Strong (Pf K pad carry ap get extra fit)
open private Line.rename_and from Q5Bounds.Q5.Lower.Frontend.CodeLineTheory
open private extendMap extendAway from Q5Bounds.Q5.Lower.Frontend.CodeSiteNumericJoinBase
variable {n m k d e : Nat} {t S W : Fin n} {p q : HF.Formula n}
  {Γ : List (HF.Formula n)} {Δ : List (HF.Formula m)} {g : Fin n → Fin m}

def Policy.Satisfied (u : Policy) (Γ : List (HF.Formula n)) (S W : Fin n) (d : Nat) : Prop :=
  ∀ {m} {Δ : List (HF.Formula m)} {g : Fin n → Fin m}, Force.extend g Γ Δ →
    ∀ (f h : Fin (1+u.width) → Fin m), f (shiftSlots 1 u.width 0) = g W →
      h (shiftSlots 1 u.width 0) = g S →
      (∀ i, i ≠ shiftSlots 1 u.width 0 → f i = h i) → Pf Δ (mixed f h u.count u.body) d

def Supports (Γ : List (HF.Formula n)) (S W : Fin n) (d : Nat) : Prop :=
  ∀ u : Policy, u.Satisfied Γ S W d

theorem Supports.map (a : Supports Γ S W d) (i : Force.extend g Γ Δ) :
    Supports Δ (g S) (g W) d := fun u _ _ _ j => a u (Force.comp i j)

theorem Supports.pad (a : Supports Γ S W d) (h : d ≤ e) : Supports Γ S W e := by
  intro u k Δ g j f y x z w
  exact Strong.pad (a u j f y x z w) h

def Attach (t : Fin n) (p : HF.Formula n) : Prop :=
  ∀ {m d} {Γ : List (HF.Formula m)} (f g h : Fin n → Fin m),
    (∀ i, i ≠ t → f i = h i) → (∀ i, i ≠ t → g i = h i) →
    Union Γ (f t) (g t) (h t) → Supports Γ (g t) (f t) d → depth p ≤ 4000 →
    Pf Γ (rename f p) d → Pf Γ (rename h p) (d+324010+depth p*64)

theorem Attach.all {p : HF.Formula (n+1)} (inside : Attach t.succ p) : Attach t (.all p) := by
  intro m d Γ f g h l r u s sm a
  have lift : Force.extend Fin.succ Γ (Γ.map (rename Fin.succ)) := fun _ j => List.mem_map_of_mem j
  have priceAt (z : Fin n → Fin m) := fit ((depth_rename z (.all p)).le.trans sm)
  have sf := priceAt f
  have sh := priceAt h
  rw [rename] at a sf sh ⊢
  rw [depth] at sm ⊢
  have z := inside (extendMap f) (extendMap g) (extendMap h)
    (extendAway l) (extendAway r) (u.map lift) ((s.map lift).pad (Nat.le_add_right d 2)) (by omega)
    (a.fresh.enlarge (max_le le_rfl sf) le_rfl)
  exact z.allI.enlarge (max_le le_rfl sh) (by omega)

theorem Attach.block {p : HF.Formula (1+k)} (h : Attach (shiftSlots 1 k 0) p) :
    Attach (0 : Fin 1) (universals 1 k p) := by
  induction k with
  | zero => exact h
  | succ k ih =>
    rw [universals]
    exact ih (Attach.all h)

theorem Attach.policy (u : Policy) (active : Overlay (shiftSlots 1 u.width 0) u.count u.body) :
    Attach 0 u.law := by
  refine Attach.block (k:=u.width) ?_
  intro m d Γ f g h l r a s sm b
  exact active f g h l r a sm b (s u (Force.sameContext Γ) f g rfl rfl
    (fun i w => (l i w).trans (r i w).symm))

theorem Attach.both (hp : Attach t p) (hq : Attach t q) : Attach t (andF p q) := by
  intro m d Γ f g h l r u s sm a
  have sf := fit ((depth_rename f (andF p q)).le.trans sm)
  have sh := fit ((depth_rename h (andF p q)).le.trans sm)
  rw [Line.rename_and] at a sf sh ⊢
  rw [depth_and] at sm ⊢
  have x := hp f g h l r u (s.pad (Nat.le_add_right d 24)) (by omega) (a.left sf)
  have y := hq f g h l r u (s.pad (Nat.le_add_right d 24)) (by omega) (a.right sf)
  exact pad (x.andI y sh) (by omega)

end Q5Bounds.Frontend.SetProof.Prepared.Comparison.Root.Proof.Scan
end
