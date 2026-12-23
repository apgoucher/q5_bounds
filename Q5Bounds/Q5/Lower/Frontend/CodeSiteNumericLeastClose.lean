import Q5Bounds.Q5.Lower.Frontend.CodeSiteNumericLeastRules

/-! # Why the intersection of live closed sets is itself closed

Every instance of the operator that is supplied to monotonicity is
available as an actual hypothesis. In particular, deriving a subset
first and cutting it in does not specialize the operator to a fixed
input row. -/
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

theorem closeBy (sz : depth O ≤ 2^243)
    (body : ∀ {m} {Δ : List (HF.Formula m)} {f : Fin n → Fin m}, Force.extend f Γ Δ →
      ∀ i, Pf Δ (.mem i (f N)) 0 → Pf Δ (Strong.test O (four (f H) (f U) (f a) (f b)) i) 0 →
        Pf Δ (.mem i (f H)) d) : Pf Γ (closedAt O N U a b H) (d+8) := by
  let num := HF.Formula.mem 0 N.succ
  let t := Strong.test O (four H.succ U.succ a.succ b.succ) 0
  have e := Force.comp (Strong.bind Γ num) (Force.addContext _ t)
  have h := body e 0 (get (.tail _ List.mem_cons_self)) (get List.mem_cons_self)
  have out : Pf (t::num::Γ.map (rename Fin.succ)) (.mem 0 H.succ) d := h
  apply out.impI.impI.allI.enlarge _ le_rfl
  simp only [price,K,t,Strong.test,depth,depth_rename,num]
  omega

theorem closed (sz : depth O ≤ 2^243) (mono : Monotone Γ O U a b)
    (t : Pf Γ (law (family O) N H (four N U a b)) 0) :
    Pf Γ (closedAt O N U a b H) (2^235+508) := by
  apply closeBy (d:=2^235+500) sz
  intro m Δ f e i ni op
  have h := carry e t
  rw [Strong.renameLaw,four_map] at h
  let live := HF.Formula.mem 0 (f U).succ
  let ok := closedAt O (f N).succ (f U).succ (f a).succ (f b).succ 0
  let Θ := ok :: live :: Δ.map (rename Fin.succ)
  have j := Force.comp (Strong.bind Δ live) (Force.addContext _ ok)
  have jh := carry j h
  rw [Strong.renameLaw,four_map] at jh

  have hcl : Pf Θ ok 0 := get List.mem_cons_self
  have l : Pf Θ live 0 := get (.tail _ List.mem_cons_self)
  have sub := least sz jh l hcl
  let S := subset (f H).succ 0
  have op₁ := carry j op
  rw [Strong.renameTest,four_map] at op₁
  have op₂ := mono (Force.comp (Force.comp e j) (Force.addContext Θ S))
    (f H).succ 0 i.succ (get List.mem_cons_self) (extra S op₁)
  have v : Pf Θ (.mem i.succ 0) (2^235+210) :=
    applyClosed sz hcl (carry j ni) (op₂.inlineProof sub)
  have w : Pf Δ (belongs O (f N) (f U) (f a) (f b) i) (2^235+218) := by
    apply v.impI.impI.allI.enlarge _ le_rfl
    simp only [price,K,depth,ok,closedDepth,live]
    omega
  rw [← familyAt] at w
  exact pad (writeAt (by rw [familyDepth]; omega) h ni w) (by decide)

theorem imageBelow (sz : depth O ≤ 2^243)
    (cl : Pf Γ (closedAt O N U a b H) 0)
    (t : Pf Γ (law O N X (four H U a b)) 0) : Pf Γ (subset X H) 128 := by
  let p := HF.Formula.mem 0 X.succ
  have e := Strong.bind Γ p
  have h := carry e t
  have r := carry e cl
  rw [Strong.renameLaw,four_map] at h
  rw [closedMap] at r
  obtain ⟨u,v⟩ := readAt (i:=0) (sz.trans (by decide)) h (get List.mem_cons_self)
  have m := applyClosed sz r u v
  exact m.impI.allI.enlarge (of_decide_eq_true rfl) (by decide)

theorem imageClosed (sz : depth O ≤ 2^243) (mono : Monotone Γ O U a b)
    (cl : Pf Γ (closedAt O N U a b H) 0)
    (t : Pf Γ (law O N X (four H U a b)) 0) :
    Pf Γ (closedAt O N U a b X) (2^235+508) := by
  apply closeBy (d:=2^235+500) sz
  intro m Δ f e i ni op
  have h := carry e t
  rw [Strong.renameLaw,four_map] at h
  have sub := imageBelow sz cl t
  let S := subset (f X) (f H)
  have v := mono (Force.comp e (Force.addContext Δ S)) (f X) (f H) i
    (get List.mem_cons_self) (extra S op)
  exact pad (writeAt (sz.trans (by decide)) h ni (v.inlineProof (carry e sub))) (by decide)
end Q5Bounds.Frontend.SetProof.Prepared.Comparison.Root.Proof.Scan.Least
end
