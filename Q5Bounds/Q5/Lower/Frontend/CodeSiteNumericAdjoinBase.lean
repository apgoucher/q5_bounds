import Q5Bounds.Q5.Lower.Frontend.CodeSiteNumericJoin

/-! # Changing a parent slot while retaining its child table

The guards and result use the old table assignment. Only the parent
premise uses the singleton assignment. On the last premise split the
address, apply the corresponding implication, and lift the common
result through the inclusion into the new table.
-/
noncomputable section
namespace Q5Bounds.Frontend.SetProof.Prepared.Comparison.Root.Proof.Scan
open Q5Bounds.Q5.Lower
open LaverWA0 VonNeumannArithmetic CodeInduction
open SetArithmetic (rename)
open GraphKit (depth depth_rename depth_and)
open Strong (Pf K pad carry ap get extra fit)
open private Line.rename_and from Q5Bounds.Q5.Lower.Frontend.CodeLineTheory
variable {n m j k : Nat} {t a b x : Fin n} {p q : HF.Formula n}

open private bySource from Q5Bounds.Q5.Lower.Frontend.CodeSiteNumericScanMerge
open private independent from Q5Bounds.Q5.Lower.Frontend.CodeSiteNumericJoined
open private Line.rename_pair Line.rename_num
  from Q5Bounds.Q5.Lower.Frontend.CodeLineTheory

/-- After j guard premises use g for the parent and f for its children. -/
def mixed (f g : Fin n → Fin m) : Nat → HF.Formula n → HF.Formula m
  | 0, .imp a b => .imp (rename g a) (rename f b)
  | j+1, .imp a b => .imp (rename f a) (mixed f g j b)
  | _, r => rename f r

def Overlay (t : Fin n) (j : Nat) (p : HF.Formula n) : Prop :=
  ∀ {m d} {Γ : List (HF.Formula m)} (f g h : Fin n → Fin m),
    (∀ i, i ≠ t → f i = h i) → (∀ i, i ≠ t → g i = h i) →
    Union Γ (f t) (g t) (h t) → depth p ≤ 4000 →
    Pf Γ (rename f p) d → Pf Γ (mixed f g j p) d →
    Pf Γ (rename h p) (d+324010+depth p*64)

theorem Overlay.imp (fixed : ∀ {m} (f g : Fin n → Fin m),
    (∀ i, i ≠ t → f i = g i) → rename f p = rename g p)
    (inside : Overlay t j q) : Overlay t (j+1) (.imp p q) := by
  intro m d Γ f g h l r u sm a b
  have cost := fit ((depth_rename h (p.imp q)).le.trans sm)
  rw [rename, fixed f h l] at a
  rw [mixed, fixed f h l] at b
  rw [rename] at cost ⊢
  rw [depth] at sm ⊢
  have arg : Pf (rename h p :: Γ) (rename h p) 0 := get List.mem_cons_self
  have out := inside f g h l r (u.map (Force.addContext _ _)) (by omega)
    (ap (extra _ a) arg) (ap (extra _ b) arg)
  exact out.impI.enlarge (max_le le_rfl cost) (by omega)

theorem Overlay.row (hk : k ≤ 1) (tx : x ≠ t) (ta : a ≠ t) (tb : b ≠ t)
    (chg : ∀ {m} (f g : Fin n → Fin m), (∀ i, i ≠ t → f i = g i) →
      Change (f t) (g t) (rename f q) (rename g q)) :
    Overlay t 0 ((entryF k t x a b).imp q) := by
  intro m d Γ f g h l r u sm L R
  have cost := fit ((depth_rename h ((entryF k t x a b).imp q)).le.trans sm)
  rw [rename,entryMap,l x tx,l a ta,l b tb] at L
  rw [mixed,entryMap,r x tx,r a ta,r b tb] at R
  rw [rename,entryMap] at cost ⊢
  rw [depth] at sm ⊢
  let E := fun t' => entryF k t' (h x) (h a) (h b)
  have arg : Pf (E (h t) :: Γ) (E (h t)) 0 := get List.mem_cons_self
  have left : Pf (E (f t) :: E (h t) :: Γ) (rename f q) (d+1) :=
    pad (ap (extra (E (f t)) (extra (E (h t)) L)) (get (d:=0) List.mem_cons_self)) (by omega)
  have right : Pf (E (g t) :: E (h t) :: Γ) (rename f q) (d+1) :=
    pad (ap (extra (E (g t)) (extra (E (h t)) R)) (get (d:=0) List.mem_cons_self)) (by omega)
  have s (z : Fin n → Fin m) : depth (rename z q) ≤ 4000 := by rw [depth_rename]; omega
  have u' := u.map (Force.addContext Γ (E (h t)))
  have cases := splitEntry (d:=200) hk u'.split arg
  have chosen := bySource cases left right (entrySize hk ..) (entrySize hk ..) (s f)
  have moved := (chg f h l).move u'.left chosen (s f) (s h)
  exact moved.impI.enlarge (max_le le_rfl cost) (by rw [depth_rename]; omega)

theorem Overlay.guards (gs : List (Rest.Guard n)) (ok : gs.all (independent t))
    (src : Overlay t j p) : Overlay t (j+gs.length) (Rest.guard gs p) := by
  induction gs with
  | nil => exact src
  | cons a gs ih =>
    rw [List.all_cons,Bool.and_eq_true] at ok
    change Overlay t (j + gs.length + 1) (a.test.imp (Rest.guard gs p))
    refine Overlay.imp ?_ (ih ok.2)
    intro m f g h
    cases a with
    | lit i j =>
      have ht : i ≠ t := of_decide_eq_true ok.1
      rw [Rest.Guard.test,Line.rename_num,Line.rename_num,h i ht]
    | pair i j r =>
      have ht : i ≠ t ∧ j ≠ t ∧ r ≠ t := of_decide_eq_true ok.1
      rw [Rest.Guard.test,Line.rename_pair,Line.rename_pair,h i ht.1,h j ht.2.1,h r ht.2.2]

end Q5Bounds.Frontend.SetProof.Prepared.Comparison.Root.Proof.Scan
end
