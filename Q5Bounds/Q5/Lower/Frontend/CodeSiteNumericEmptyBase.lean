import Q5Bounds.Q5.Lower.Frontend.CodeSiteNumericJoin

/-! # Empty tables satisfy guarded row laws

The parent entry in every scan row requires an address in the table.
An empty table therefore needs no choice of operands or children.
-/
noncomputable section
namespace Q5Bounds.Frontend.SetProof.Prepared.Comparison.Root.Proof.Scan
open Q5Bounds.Q5.Lower
open LaverWA0 VonNeumannArithmetic CodeInduction
open SetArithmetic (rename)
open GraphKit (depth depth_rename depth_and)
open Strong (Pf K get ap extra carry pad)
open Row.Rejection.Trail (Fits done)
open private Line.rename_and from Q5Bounds.Q5.Lower.Frontend.CodeLineTheory
variable {n k : Nat} {Γ : List (HF.Formula n)} {W p a b : Fin n} {P Q : HF.Formula n}

structure Blank (W : Fin n) (P : HF.Formula n) : Prop where
  run : ∀ {m} {Δ : List (HF.Formula m)} (f : Fin n → Fin m), Pf Δ (empty (f W)) 0 →
    Fits Δ (rename f P) (4000 + 32 * depth P)

theorem Blank.and (l : Blank W P) (r : Blank W Q) : Blank W (andF P Q) := by
  constructor
  intro m Δ f o
  rw [Line.rename_and,depth_and]
  exact ((l.run f o).and (r.run f o)).pad (by omega)

theorem Blank.imp (r : Blank W Q) : Blank W (.imp P Q) := by
  constructor
  intro m Δ f o
  rw [rename,depth]
  exact (r.run f (extra (rename f P) o)).imp.pad (by omega)

theorem Blank.all {R : HF.Formula (n+1)} (h : Blank W.succ R) : Blank W (.all R) := by
  constructor
  intro m Δ f o
  have lift : Force.extend Fin.succ Δ (Δ.map (rename Fin.succ)) := fun _ j => List.mem_map_of_mem j
  let g : Fin (n+1) → Fin (m+1) := Fin.cases (0 : Fin (m+1)) (Fin.succ ∘ f)
  rw [rename,depth]
  exact (h.run g (carry lift o)).all.pad (by omega)

theorem Blank.block {R : HF.Formula (n+k)} (h : Blank (shiftSlots n k W) R) :
    Blank W (universals n k R) := by
  induction k with
  | zero => exact h
  | succ k ih => exact ih (Blank.all h)

theorem Blank.guards (gs : List (Rest.Guard n)) (r : Blank W Q) :
    Blank W (Rest.guard gs Q) := by
  induction gs with
  | nil => exact r
  | cons x xs ih => exact Blank.imp ih

theorem rejectEmpty (hk : k ≤ 1) (o : Pf Γ (empty W) 0)
    (e : Pf Γ (entryF k W p a b) 0) : Pf Γ .bot 3003 := by
  refine withEntry (d:=3) hk e (of_decide_eq_true rfl) ?_
  intro m Δ f h i _ _ _ _ hi _
  have z : Pf Δ (empty (f W)) 0 := carry h o
  have no : Pf Δ ((HF.Formula.mem i (f W)).imp .bot) 2 :=
    (z.allE i).enlarge (of_decide_eq_true rfl) le_rfl
  exact ap no hi

theorem Blank.row (k : Nat) (hk : k ≤ 1) (W p a b : Fin n) (Q : HF.Formula n) :
    Blank W ((entryF k W p a b).imp Q) := by
  constructor
  intro m Δ f z
  rw [rename,entryMap]
  refine Fits.pad (Fits.imp (d:=3900) ?_) (by omega)
  intro sz
  let E := entryF k (f W) (f p) (f a) (f b)
  have bad := rejectEmpty hk (extra E z)
    (show Pf (E :: Δ) E 0 from get List.mem_cons_self)
  apply (extra ((rename f Q).imp .bot) bad).impI.classical.enlarge _ (by decide)
  simp only [price,depth,Strong.K]
  omega

theorem Blank.truth : Blank W (.imp .bot .bot) := by
  constructor
  intro m Δ f _
  have q : Pf (HF.Formula.bot :: Δ) .bot 0 := get List.mem_cons_self
  exact (done q).imp.pad (by omega)

end Q5Bounds.Frontend.SetProof.Prepared.Comparison.Root.Proof.Scan
end
