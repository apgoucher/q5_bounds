import Q5Bounds.Q5.Lower.Frontend.CodeSitePositiveProofWrite

/-! # Moving entries between numerical tables -/

noncomputable section
namespace Q5Bounds.Frontend.SetProof.Prepared.Comparison.Root.Proof.Scan
open Q5Bounds.Q5.Lower
open LaverWA0 VonNeumannArithmetic CodeInduction
open SetArithmetic (rename)
open GraphKit (depth depth_rename depth_ex depth_and)
open Strong (Pf K pad carry ap get extra fit)
open Row.Rejection.Trail (Fits done)
open private Line.rename_ex Line.rename_number Line.rename_and
  from Q5Bounds.Q5.Lower.Frontend.CodeLineTheory
variable {n m d e k : Nat} {Γ : List (HF.Formula n)} {Δ : List (HF.Formula m)}
  {g : Fin n → Fin m} {W A B C x a b : Fin n} {P Q : HF.Formula n}

/-- Only the occupied numerical addresses are relevant to a row. -/
structure Included (Γ : List (HF.Formula n)) (A B : Fin n) (d : Nat) : Prop where
  use : ∀ {m} {Δ : List (HF.Formula m)} {f : Fin n → Fin m},
    Force.extend f Γ Δ → ∀ i, AddSeed.Pf Δ (number i) 0 →
    Pf Δ (.mem i (f A)) 0 → Pf Δ (.mem i (f B)) d

theorem Included.map (u : Included Γ A B d) (h : Force.extend g Γ Δ) :
    Included Δ (g A) (g B) d :=
  ⟨fun j => u.use (Force.comp h j)⟩

theorem Included.refl : Included Γ A A 0 := ⟨fun _ _ _ i => i⟩

theorem Included.trans (u : Included Γ A B d) (v : Included Γ B C e) :
    Included Γ A C (d+e) := by
  constructor
  intro m Δ f h i ni a
  have j := Force.addContext Δ (.mem i (f B))
  have b := v.use (Force.comp h j) i (DecoderArithmetic.Values.num j ni) (get List.mem_cons_self)
  exact b.inlineProof (u.use h i ni a)

theorem Included.liftEntry (u : Included Γ A B d) (hk : k ≤ 1)
    (src : Pf Γ (entryF k A x a b) e) : Pf Γ (entryF k B x a b) (e+d+3200) := by
  refine pad (withEntry (Q:=entryF k B x a b) (d:=d+200) hk src
    ((entrySize hk ..).trans (by decide)) ?_) (by omega)
  intro m Δ f j i h r w ni hit addr
  rw [entryMap]
  exact pad (entered hk addr (u.use j i ni hit)) (by omega)

/-- A positive change in a child formula. The parent slot is treated
separately, since accepting a table is not monotone. -/
inductive Change : {n : Nat} → Fin n → Fin n → HF.Formula n → HF.Formula n → Prop
  | same {n : Nat} {A B : Fin n} {P : HF.Formula n} : Change A B P P
  | entry {n k : Nat} {A B x a b : Fin n} (hk : k ≤ 1) : Change A B (entryF k A x a b) (entryF k B x a b)
  | both {n : Nat} {A B : Fin n} {P Q R S : HF.Formula n} : Change A B P Q → Change A B R S →
      Change A B (andF P R) (andF Q S)
  | imp {n : Nat} {A B : Fin n} {P Q R : HF.Formula n} : Change A B P Q → Change A B (.imp R P) (.imp R Q)
  | all {n : Nat} {A B : Fin n} {p q : HF.Formula (n+1)} : Change A.succ B.succ p q → Change A B (.all p) (.all q)
  | ex {n : Nat} {A B : Fin n} {p q : HF.Formula (n+1)} : Change A.succ B.succ p q → Change A B
      (VonNeumannArithmetic.ex p) (VonNeumannArithmetic.ex q)

end Q5Bounds.Frontend.SetProof.Prepared.Comparison.Root.Proof.Scan
end
