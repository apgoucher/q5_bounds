import Q5Bounds.Frontend.Logic
import Q5Bounds.Q5.Lower.Frontend.Meter

/-! Compositional charges for open derived rules. These lemmas allow
symbolic estimates without expanding a previously checked proof. -/
namespace Q5Bounds.Frontend.Proof
open LaverWA0 YesMetaZFC.Logic YesMetaZFC.Logic.FirstOrder
open CutoffCompactness ScopeCalculus MoveLive
variable {F : Ctx} {Γ : Assumptions F} {p q r : Form F}

@[simp] theorem height_useLemma (d : Proof [] p) (Δ : Assumptions F) :
    (d.useLemma (Δ := Δ)).height = d.height + Δ.length := by
  induction Δ with
  | nil => rfl
  | cons a Δ ih =>
    change ((d.useLemma (Δ := Δ)).weaken a).height = _
    rw [height,ih,List.length_cons,Nat.add_assoc]

@[simp] theorem rank_useLemma (d : Proof [] p) (Δ : Assumptions F) :
    (d.useLemma (Δ := Δ)).rank = d.rank := by
  induction Δ with
  | nil => rfl
  | cons a Δ ih =>
    change ((d.useLemma (Δ := Δ)).weaken a).rank = _
    rw [rank,ih]

@[simp] theorem height_cut (d : Proof Γ p) (body : Proof (p :: Γ) q) :
    (d.cut body).height = max d.height (body.height + 1) + 1 := by
  rw [cut,height,height]

@[simp] theorem rank_cut (d : Proof Γ p) (body : Proof (p :: Γ) q) :
    (d.cut body).rank = max d.rank (max body.rank (formulaRank (p.imp q))) := by
  rw [cut,rank,rank]

@[simp] theorem height_andI (a : Proof Γ p) (b : Proof Γ q) :
    (andI a b).height = max b.height (a.height + 1) + 1 := by
  simp only [andI,height,Nat.max_zero]

@[simp] theorem rank_andI (a : Proof Γ p) (b : Proof Γ q) :
    (andI a b).rank = max b.rank (max a.rank (formulaRank (p.imp (q.imp (p.conj q))))) := by
  simp only [andI,rank]

@[simp] theorem height_iffI (a : Proof Γ (p.imp q)) (b : Proof Γ (q.imp p)) :
    (iffI a b).height = max b.height (a.height + 1) + 1 := by
  simp only [iffI,height,Nat.max_zero]

@[simp] theorem rank_iffI (a : Proof Γ (p.imp q)) (b : Proof Γ (q.imp p)) :
    (iffI a b).rank = max b.rank (max a.rank (formulaRank ((p.imp q).imp ((q.imp p).imp (p.iff q))))) := by
  simp only [iffI,rank]

@[simp] theorem height_contradiction (a : Proof Γ p) (b : Proof Γ p.neg) :
    (contradiction a b).height = max b.height (a.height + 1) + 1 := by
  simp only [contradiction,height,Nat.max_zero]

@[simp] theorem rank_contradiction (a : Proof Γ p) (b : Proof Γ p.neg) :
    (contradiction a b).rank = max b.rank (max a.rank (formulaRank (p.imp (p.neg.imp .falsum)))) := by
  simp only [contradiction,rank]

@[simp] theorem height_left (d : Proof Γ (p.conj q)) :
    d.left.height = d.height + 1 := by
  simp only [left,height,Nat.max_zero]

@[simp] theorem rank_left (d : Proof Γ (p.conj q)) :
    d.left.rank = max d.rank (formulaRank ((p.conj q).imp p)) := by
  simp only [left,rank]

@[simp] theorem height_right (d : Proof Γ (p.conj q)) :
    d.right.height = d.height + 1 := by
  simp only [right,height,Nat.max_zero]

@[simp] theorem rank_right (d : Proof Γ (p.conj q)) :
    d.right.rank = max d.rank (formulaRank ((p.conj q).imp q)) := by
  simp only [right,rank]

@[simp] theorem height_forward (d : Proof Γ (p.iff q)) :
    d.forward.height = d.height + 1 := by
  simp only [forward,height,Nat.max_zero]

@[simp] theorem rank_forward (d : Proof Γ (p.iff q)) :
    d.forward.rank = max d.rank (formulaRank ((p.iff q).imp (p.imp q))) := by
  simp only [forward,rank]

@[simp] theorem height_backward (d : Proof Γ (p.iff q)) :
    d.backward.height = d.height + 1 := by
  simp only [backward,height,Nat.max_zero]

@[simp] theorem rank_backward (d : Proof Γ (p.iff q)) :
    d.backward.rank = max d.rank (formulaRank ((p.iff q).imp (q.imp p))) := by
  simp only [backward,rank]

end Q5Bounds.Frontend.Proof
