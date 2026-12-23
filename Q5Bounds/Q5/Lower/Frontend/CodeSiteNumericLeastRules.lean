import Q5Bounds.Q5.Lower.Frontend.CodeSiteNumericLeastBase

/-! # Reading an intersection and specializing closedness at a number -/
noncomputable section
namespace Q5Bounds.Frontend.SetProof.Prepared.Comparison.Root.Proof.Scan.Least
open Q5Bounds.Q5.Lower
open LaverWA0 VonNeumannArithmetic CodeInduction
open SetArithmetic (rename)
open GraphKit (depth depth_and depth_ex depth_rename)
open Strong (Pf K pad ap carry get extra test part law row)
open Source.Forcing.Decoder (four four_map)
open Superhuge (subset)
variable {n m d e : Nat} {Γ : List (HF.Formula n)} {Δ : List (HF.Formula m)}
  {f : Fin n → Fin m} {U N H X Y i a b : Fin n} {O : HF.Formula 5}
  {s : Fin 6 → Fin n} {G : HF.Formula 1} {Λ : List (HF.Formula 0)}
  {σ : Fin 4 → Fin n} {Q : HF.Formula n}

theorem partDepth (O : HF.Formula 5) (N : Fin n) (σ : Fin 4 → Fin n) (i : Fin n) :
    depth (Strong.part O N σ i) = depth O + 3 := by
  simp only [Strong.part,depth_and,depth,Strong.test,depth_rename]
  omega

theorem rowDepth (O : HF.Formula 5) (N H : Fin n) (σ : Fin 4 → Fin n) (i : Fin n) :
    depth (Strong.row O N H σ i) = depth O + 7 := by
  simp only [Strong.row,depth_and,depth,partDepth]
  omega

theorem lawDepth (O : HF.Formula 5) (N H : Fin n) (σ : Fin 4 → Fin n) :
    depth (law O N H σ) = depth O + 8 := by
  rw [law,depth,rowDepth]

theorem setDepth (O : HF.Formula 5) (N : Fin n) (σ : Fin 4 → Fin n) :
    depth (Strong.subset O N σ) = depth O + 11 := by
  rw [Strong.subset,depth_ex,lawDepth]

theorem rowAt (sz : depth O ≤ 2^244) (t : Pf Γ (law O N H σ) 0) (i : Fin n) :
    Pf Γ ((HF.Formula.mem i H).imp (Strong.part O N σ i)) 26 ∧
    Pf Γ ((Strong.part O N σ i).imp (.mem i H)) 26 := by
  have h := (t.allE i).enlarge (max_le le_rfl (show price (law O N H σ) ≤ K by
    rw [price,lawDepth]; unfold K; omega)) le_rfl
  rw [Strong.renameRow] at h
  have q : price (Strong.row O N H σ i) ≤ K := by rw [price,rowDepth]; unfold K; omega
  exact ⟨h.left q, h.right q⟩

theorem readAt (sz : depth O ≤ 2^244) (t : Pf Γ (law O N H σ) 0)
    (mem : Pf Γ (.mem i H) 0) :
    Pf Γ (.mem i N) 51 ∧ Pf Γ (Strong.test O σ i) 51 := by
  have p := ap (rowAt sz t i).1 mem
  have q : price (Strong.part O N σ i) ≤ K := by rw [price,partDepth]; unfold K; omega
  exact ⟨p.left q,p.right q⟩

theorem writeAt (sz : depth O ≤ 2^244) (t : Pf Γ (law O N H σ) 0)
    (num : Pf Γ (.mem i N) d) (ok : Pf Γ (Strong.test O σ i) e) :
    Pf Γ (.mem i H) (max d e+64) := by
  have q : price (Strong.part O N σ i) ≤ K := by rw [price,partDepth]; unfold K; omega
  exact pad (ap (rowAt sz t i).2 (num.andI ok q)) (by omega)

theorem smaller (sz : depth O ≤ 2^244) (t : Pf Γ (law O N H σ) 0) :
    Pf Γ (subset H N) 2048 := by
  let p := HF.Formula.mem 0 H.succ
  have h := carry (Strong.bind Γ p) t
  rw [Strong.renameLaw] at h
  have v := (readAt (i:=0) sz h (get List.mem_cons_self)).1
  exact v.impI.allI.enlarge (of_decide_eq_true rfl) (by decide)

theorem applyClosed (sz : depth O ≤ 2^243)
    (cl : Pf Γ (closedAt O N U a b Y) 0)
    (num : Pf Γ (.mem i N) d)
    (v : Pf Γ (Strong.test O (four Y U a b) i) e) : Pf Γ (.mem i Y) (max d e+10) := by
  have k : price (closedAt O N U a b Y) ≤ K := by
    rw [price,closedDepth]; unfold K; omega
  have h := (cl.allE i).enlarge (max_le le_rfl k) le_rfl
  rw [rename,rename,rename,Strong.renameTest,four_map] at h
  exact pad (ap (ap h num) v) (by omega)

/-- The intersection is contained in every live closed set. The ambient
numbers alone bound the argument to the operator, never the set Y. -/
theorem least (sz : depth O ≤ 2^243)
    (t : Pf Γ (law (family O) N H (four N U a b)) 0) (ly : Pf Γ (.mem Y U) 0)
    (cl : Pf Γ (closedAt O N U a b Y) 0) : Pf Γ (subset H Y) 200 := by
  let p := HF.Formula.mem 0 H.succ
  have e := Strong.bind Γ p
  have h := carry e t
  rw [Strong.renameLaw,four_map] at h
  have v := (readAt (i:=0) (by rw [familyDepth]; omega) h (get List.mem_cons_self)).2
  rw [familyAt] at v
  have k : price (belongs O N.succ U.succ a.succ b.succ 0) ≤ K := by
    rw [price,belongsDepth]; unfold K; omega
  have j := (v.allE Y.succ).enlarge (max_le le_rfl k) le_rfl
  rw [rename,rename,rename,closedMap] at j
  have tc := carry e cl
  rw [closedMap] at tc
  have u := ap (ap j (carry e ly)) tc
  exact u.impI.allI.enlarge (of_decide_eq_true rfl) (by decide)
end Q5Bounds.Frontend.SetProof.Prepared.Comparison.Root.Proof.Scan.Least
end
