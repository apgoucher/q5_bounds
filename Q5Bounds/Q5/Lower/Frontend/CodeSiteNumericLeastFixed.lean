import Q5Bounds.Q5.Lower.Frontend.CodeSiteNumericLeastClose

/-! # The two inclusions identify the actual separated operator image

Closedness implies O(H) ⊆ H. Monotonicity therefore makes O(H) closed,
so minimality applied to this same live image gives H ⊆ O(H).
-/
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

private theorem replaceOutput (sz : depth O ≤ 2^243) (t : Pf Γ (law O N X σ) 0)
    (left : Pf Γ (subset H X) 200) (right : Pf Γ (subset X H) 128) :
    Pf Γ (law O N H σ) 1000 := by
  let A := HF.Formula.mem 0 H.succ
  let B := Strong.part O N.succ (Fin.succ ∘ σ) 0
  have h := t.subst Fin.succ
  rw [Strong.renameLaw] at h
  have dirs := rowAt (sz.trans (by decide)) h 0
  have xs := ((left.subst Fin.succ).allE 0).enlarge
    (max_le le_rfl (show price (rename Fin.succ (subset H X)) ≤ K from of_decide_eq_true rfl)) le_rfl
  have ys := ((right.subst Fin.succ).allE 0).enlarge
    (max_le le_rfl (show price (rename Fin.succ (subset X H)) ≤ K from of_decide_eq_true rfl)) le_rfl
  have ix : Pf (A :: Γ.map (rename Fin.succ)) A 0 := get List.mem_cons_self
  have jx : Pf (B :: Γ.map (rename Fin.succ)) B 0 := get List.mem_cons_self
  have f : Pf (Γ.map (rename Fin.succ)) (A.imp B) 300 := by
    apply (ap (extra A dirs.1) (ap (extra A xs) ix)).impI.enlarge _ (by decide)
    simp only [price,K,A,depth,partDepth]; omega
  have b : Pf (Γ.map (rename Fin.succ)) (B.imp A) 300 := by
    apply (ap (extra B ys) (ap (extra B dirs.2) jx)).impI.enlarge _ (by decide)
    simp only [price,K,B,depth,partDepth,depth_rename]; omega
  have z := f.andI b (by simp only [price,K,A,B,depth_and,depth,partDepth]; omega)
  apply z.allI.enlarge _ (by decide)
  simp only [price,K,A,B,depth_and,depth,partDepth]; omega

theorem coincide (sz : depth O ≤ 2^243) (mono : Monotone Γ O U a b)
    (t : Pf Γ (law (family O) N H (four N U a b)) 0)
    (lx : Pf Γ (.mem X U) 0) (u : Pf Γ (law O N X (four H U a b)) 0) :
    Pf Γ (law O N H (four H U a b)) (2^236+3000) := by
  let C := closedAt O N U a b H
  let D := closedAt O N U a b X
  have c : Pf (C::Γ) C 0 := get List.mem_cons_self
  have d : Pf (D::C::Γ) D 0 := get List.mem_cons_self
  have sub := imageBelow sz c (extra C u)
  have low := least sz (extra D (extra C t)) (extra D (extra C lx)) d
  have x := replaceOutput sz (extra D (extra C u)) low (extra D sub)
  have im := imageClosed sz (mono.map (Force.addContext _ C)) c (extra C u)
  exact pad ((x.inlineProof im).inlineProof (closed sz mono t)) (by decide)

structure Fixed (Γ : List (HF.Formula n)) (O : HF.Formula 5) (N U a b H : Fin n) : Prop where
  small : depth O ≤ 2^243
  live : Pf Γ (.mem H U) 0
  intersection : Pf Γ (law (family O) N H (four N U a b)) 0
  equation : Pf Γ (law O N H (four H U a b)) 0

theorem Fixed.map (t : Fixed Γ O N U a b H) (k : Force.extend f Γ Δ) :
    Fixed Δ O (f N) (f U) (f a) (f b) (f H) := by
  have r := carry k t.intersection
  have s := carry k t.equation
  rw [Strong.renameLaw,four_map] at r s
  exact ⟨t.small, carry k t.live, r, s⟩

theorem Fixed.into (t : Fixed Γ O N U a b H) (ni : Pf Γ (.mem i N) d)
    (h : Pf Γ (Strong.test O (four H U a b) i) e) : Pf Γ (.mem i H) (max d e+64) :=
  writeAt (t.small.trans (by decide)) t.equation ni h

theorem Fixed.out (t : Fixed Γ O N U a b H) (h : Pf Γ (.mem i H) 0) :
    Pf Γ (.mem i N) 51 ∧ Pf Γ (Strong.test O (four H U a b) i) 51 :=
  readAt (t.small.trans (by decide)) t.equation h

theorem Fixed.below (t : Fixed Γ O N U a b H) (ly : Pf Γ (.mem Y U) 0)
    (cl : Pf Γ (closedAt O N U a b Y) 0) : Pf Γ (subset H Y) 200 :=
  least t.small t.intersection ly cl
end Q5Bounds.Frontend.SetProof.Prepared.Comparison.Root.Proof.Scan.Least
end
