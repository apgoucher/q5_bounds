import Q5Bounds.Q5.Lower.Frontend.CodeSiteNumericScanMerge

/-! # Union of tables under a row of universally bound guards

A row has one distinguished slot for its table. The other slots have
the same values in both source assignments and the target assignment.
The entry premise can then be split at its numerical address before
transporting the positive conclusion from the corresponding table.
-/
noncomputable section
namespace Q5Bounds.Frontend.SetProof.Prepared.Comparison.Root.Proof.Scan
open Q5Bounds.Q5.Lower
open LaverWA0 VonNeumannArithmetic CodeInduction
open SetArithmetic (rename)
open GraphKit (depth depth_rename depth_and)
open Strong (Pf K pad carry ap get extra fit)
open private Line.rename_and from Q5Bounds.Q5.Lower.Frontend.CodeLineTheory
variable {n m k : Nat} {t a b x : Fin n} {p q : HF.Formula n}

def Merge (t : Fin n) (p : HF.Formula n) : Prop :=
  ∀ {m d} {Γ : List (HF.Formula m)} (f g h : Fin n → Fin m),
    (∀ i, i ≠ t → f i = h i) → (∀ i, i ≠ t → g i = h i) →
    Union Γ (f t) (g t) (h t) → depth p ≤ 4000 →
    Pf Γ (rename f p) d → Pf Γ (rename g p) d →
    Pf Γ (rename h p) (d+324010+depth p*64)

theorem Merge.imp (fixed : ∀ {m} (f g : Fin n → Fin m),
    (∀ i, i ≠ t → f i = g i) → rename f p = rename g p)
    (inside : Merge t q) : Merge t (.imp p q) := by
  intro m d Γ f g h l r u sm a b
  have cost := fit ((depth_rename h (p.imp q)).le.trans sm)
  rw [rename, fixed f h l] at a
  rw [rename, fixed g h r] at b
  rw [rename] at cost ⊢
  rw [depth] at sm ⊢
  have arg : Pf (rename h p :: Γ) (rename h p) 0 := get List.mem_cons_self
  have out := inside f g h l r (u.map (Force.addContext _ _)) (by omega)
    (ap (extra _ a) arg) (ap (extra _ b) arg)
  exact out.impI.enlarge (max_le le_rfl cost) (by omega)

theorem Merge.row (hk : k ≤ 1) (tx : x ≠ t) (ta : a ≠ t) (tb : b ≠ t)
    (chg : ∀ {m} (f g : Fin n → Fin m), (∀ i, i ≠ t → f i = g i) →
      Change (f t) (g t) (rename f q) (rename g q)) :
    Merge t ((entryF k t x a b).imp q) := by
  intro m d Γ f g h l r u sm L R
  have cost := fit ((depth_rename h ((entryF k t x a b).imp q)).le.trans sm)
  rw [rename,entryMap,l x tx,l a ta,l b tb] at L
  rw [rename,entryMap,r x tx,r a ta,r b tb] at R
  rw [rename,entryMap] at cost ⊢
  rw [depth] at sm ⊢
  let E := fun t' => entryF k t' (h x) (h a) (h b)
  have arg : Pf (E (h t) :: Γ) (E (h t)) 0 := get List.mem_cons_self
  have left : Pf (E (f t) :: E (h t) :: Γ) (rename f q) (d+1) :=
    pad (ap (extra (E (f t)) (extra (E (h t)) L)) (get (d:=0) List.mem_cons_self)) (by omega)
  have right : Pf (E (g t) :: E (h t) :: Γ) (rename g q) (d+1) :=
    pad (ap (extra (E (g t)) (extra (E (h t)) R)) (get (d:=0) List.mem_cons_self)) (by omega)
  have s (z : Fin n → Fin m) : depth (rename z q) ≤ 4000 := by rw [depth_rename]; omega
  have out := (u.map (Force.addContext Γ (E (h t)))).row hk arg left right
    (chg f h l) (chg g h r) (s f) (s g) (s h)
  exact out.impI.enlarge (max_le le_rfl cost) (by omega)

private def extendMap (f : Fin n → Fin m) : Fin (n+1) → Fin (m+1) :=
  Fin.cases 0 (Fin.succ ∘ f)

private theorem extendAway {f g : Fin n → Fin m} (v : ∀ i, i ≠ t → f i = g i) :
    ∀ i : Fin (n+1), i ≠ t.succ → extendMap f i = extendMap g i := by
  refine Fin.cases (fun _ => rfl) ?_
  intro i k
  exact congrArg Fin.succ (v i (fun a => k (congrArg Fin.succ a)))

theorem Merge.all {p : HF.Formula (n+1)} (inside : Merge t.succ p) : Merge t (.all p) := by
  intro m d Γ f g h l r u sm a b
  have lift : Force.extend Fin.succ Γ (Γ.map (rename Fin.succ)) := fun _ j => List.mem_map_of_mem j
  have s (z : Fin n → Fin m) := fit ((depth_rename z (.all p)).le.trans sm)
  have sf := s f
  have sg := s g
  have sh := s h
  rw [rename] at a b sf sg sh ⊢
  rw [depth] at sm ⊢
  have z := inside (extendMap f) (extendMap g) (extendMap h)
    (extendAway l) (extendAway r) (u.map lift) (by omega)
    (a.fresh.enlarge (max_le le_rfl sf) le_rfl) (b.fresh.enlarge (max_le le_rfl sg) le_rfl)
  exact z.allI.enlarge (max_le le_rfl sh) (by omega)

theorem Merge.block {p : HF.Formula (1+k)} (h : Merge (shiftSlots 1 k 0) p) :
    Merge (0 : Fin 1) (universals 1 k p) := by
  induction k with
  | zero => exact h
  | succ k ih =>
    rw [universals]
    exact ih (Merge.all h)

theorem Merge.both (hp : Merge t p) (hq : Merge t q) : Merge t (andF p q) := by
  intro m d Γ f g h l r u sm a b
  have s (z : Fin n → Fin m) := fit ((depth_rename z (andF p q)).le.trans sm)
  have sf := s f
  have sg := s g
  have sh := s h
  rw [Line.rename_and] at a b sf sg sh ⊢
  rw [depth_and] at sm ⊢
  have x := hp f g h l r u (by omega) (a.left sf) (b.left sg)
  have y := hq f g h l r u (by omega) (a.right sf) (b.right sg)
  exact pad (x.andI y sh) (by omega)

end Q5Bounds.Frontend.SetProof.Prepared.Comparison.Root.Proof.Scan
end
