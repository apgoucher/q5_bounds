import Q5Bounds.Q5.Lower.Frontend.CodeLinkInputs

/-! # Packaging the guards contributed by the set quantifiers -/
noncomputable section
namespace Q5Bounds.Frontend.CodeInduction.ForcedFinish.Link
open LaverWA0 YesMetaZFC.Logic YesMetaZFC.Logic.FirstOrder
open CutoffCompactness ScopeCalculus MoveLive
open Source (Deduction)
variable {F : Ctx} {Γ : Assumptions F} {d e k : Nat} {p q : Form F}

private structure Paid (Γ : Assumptions F) (p : Form F) (k d : Nat) : Prop where
  proof : Deduction Γ p k d
  cap : formulaRank p + 4 ≤ k

private theorem Paid.proj (h : Paid Γ (p.conj q) k d) :
    Paid Γ p k (d+1) ∧ Paid Γ q k (d+1) := by
  have w := h.cap
  rw [formulaRank] at w
  exact ⟨⟨h.proof.left.enlarge (by simp only [formulaRank]; omega) le_rfl,by omega⟩,
    ⟨h.proof.right.enlarge (by simp only [formulaRank]; omega) le_rfl,by omega⟩⟩

private theorem Paid.pair (a : Paid Γ p k d) (b : Paid Γ q k e) :
    Paid Γ (p.conj q) k (max e (d+1) + 1) := by
  have u := a.cap
  have v := b.cap
  exact ⟨(a.proof.andI b.proof).enlarge (by simp only [formulaRank]; omega) le_rfl,
    by rw [formulaRank]; omega⟩

private theorem Paid.first (h : Ref Γ p) (cap : formulaRank p + 4 ≤ k) : Paid Γ p k 0 :=
  ⟨(Deduction.hyp h).enlarge (Nat.zero_le _) le_rfl,cap⟩

def bare (a b i j s t c : Form F) :=
  a.conj (b.conj (i.conj (j.conj (s.conj (t.conj c)))))

def full (a b i j s t c u v w y : Form F) :=
  (u.conj (a.conj b)).conj (((v.conj i).conj ((w.conj j).conj
    ((y.conj s).conj t))).conj c)

variable {a b i j s t c u v w y : Form F}

theorem bareRank (h : formulaRank (full a b i j s t c u v w y) ≤ k) :
    formulaRank (bare a b i j s t c) ≤ k := by
  simp only [bare,full,formulaRank,max_le_iff] at *
  exact ⟨h.1.2.1,h.1.2.2,h.2.1.1.2,h.2.1.2.1.2,h.2.1.2.2.1.2,h.2.1.2.2.2,h.2.2⟩

theorem addGuards (U : Ref Γ u) (V : Ref Γ v) (W : Ref Γ w) (Y : Ref Γ y)
    (h : formulaRank (full a b i j s t c u v w y) ≤ k) :
    Deduction (bare a b i j s t c :: Γ) (full a b i j s t c u v w y) (k+4) 24 := by
  have P : Paid (bare a b i j s t c :: Γ) (bare a b i j s t c) (k+4) 0 :=
    Paid.first .here (Nat.add_le_add_right (bareRank h) _)
  simp only [full,formulaRank,max_le_iff] at h
  have A := Paid.first (Ref.there (q:=bare a b i j s t c) U) (Nat.add_le_add_right h.1.1 4)
  have B := Paid.first (Ref.there (q:=bare a b i j s t c) V) (Nat.add_le_add_right h.2.1.1.1 4)
  have C := Paid.first (Ref.there (q:=bare a b i j s t c) W) (Nat.add_le_add_right h.2.1.2.1.1 4)
  have D := Paid.first (Ref.there (q:=bare a b i j s t c) Y) (Nat.add_le_add_right h.2.1.2.2.1.1 4)
  obtain ⟨a',p₂⟩ := P.proj
  obtain ⟨b',p₃⟩ := p₂.proj
  obtain ⟨i',p₄⟩ := p₃.proj
  obtain ⟨j',p₅⟩ := p₄.proj
  obtain ⟨s',p₆⟩ := p₅.proj
  obtain ⟨t',c'⟩ := p₆.proj
  have law := (B.pair i').pair ((C.pair j').pair ((D.pair s').pair t'))
  exact ((A.pair (a'.pair b')).pair (law.pair c')).proof.enlarge le_rfl (by decide)

end Q5Bounds.Frontend.CodeInduction.ForcedFinish.Link
end
