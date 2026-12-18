import Q5Bounds.Q5.Lower.Frontend.CodeAll

/-! # Opening a decoder in an existing proof context

The decoder witnesses may depend on the request. Only the answer
formula and old assumptions must be independent of them.
-/
namespace Q5Bounds.Frontend.CodeInduction.Telescope
open Q5Bounds.Q5 Q5Bounds.Q5.Lower
open LaverWA0 YesMetaZFC.Logic YesMetaZFC.Logic.FirstOrder
open CutoffCompactness ScopeCalculus MoveLive
open Source (Deduction)
open Proof
open GraphKit (quantify)
variable {F : Ctx} {Γ : Assumptions F} {k d : Nat}

def lift (p : Form F) : (B : Ctx) → Form (B ++ F)
  | [] => p
  | s :: B => (lift p B).weakenFree s

def extend (Γ : Assumptions F) : (B : Ctx) → Assumptions (B ++ F)
  | [] => Γ
  | s :: B => liftHyps s (extend Γ B)

def witnesses (F : Ctx) : (B : Ctx) → Form (B ++ F) → Form F
  | [], p => p
  | s :: B, p => witnesses F B (p.existsFreeTop s)

theorem rank_lift (q : Form F) (B : Ctx) : formulaRank (lift q B) = formulaRank q := by
  induction B with
  | nil => rfl
  | cons s B ih => rw [lift,formulaRank_weaken,ih]

theorem universal (B : Ctx) (p : Form (B ++ F)) (hp : formulaRank p ≤ k)
    (body : Deduction (extend Γ B) p k d) :
    Deduction Γ (quantify F B p) (k+2*B.length) (d+B.length) := by
  induction B generalizing k d with
  | nil => exact body.enlarge (by simp) (by simp)
  | cons s B ih =>
    have rank : formulaRank (p.forallFreeTop s) ≤ k+2 := by rw [formulaRank_all]; omega
    have inner : Deduction (extend Γ B) (p.forallFreeTop s) (k+2) (d+1) :=
      (Deduction.allI (s := s) body).enlarge (by omega) le_rfl
    apply (ih _ rank inner).enlarge <;> rw [List.length_cons] <;> omega

private theorem collapse (q : Form F) (hq : formulaRank q + 1 ≤ k)
    (B : Ctx) (p : Form (B ++ F)) (hp : formulaRank p ≤ k)
    (body : Deduction (extend Γ B) (p.imp (lift q B)) (k+4) d) :
    Deduction Γ ((witnesses F B p).imp q) (k+4) (d+2*B.length) := by
  induction B generalizing d with
  | nil => exact body.enlarge le_rfl (by simp)
  | cons s B ih =>
    change Deduction (liftHyps s (extend Γ B)) (p.imp ((lift q B).weakenFree s)) (k+4) d at body
    obtain ⟨a,ar,ah⟩ := body
    have r : formulaRank (p.existsFreeTop s) ≤ k := by
      have h : sortRank s ≤ 1 := by cases s <;> decide
      rw [formulaRank_ex]
      omega
    have inner : Deduction (extend Γ B) ((p.existsFreeTop s).imp (lift q B)) (k+4) (d+2) := by
      refine ⟨.mp (.logical (.exists_elimination s p (lift q B))) (.allI a),?_,?_⟩
      · have h : sortRank s ≤ 1 := by cases s <;> decide
        simp only [Proof.rank,formulaRank_all,formulaRank_ex,formulaRank,formulaRank_weaken,rank_lift]
        omega
      · simp only [Proof.height,Nat.max_zero]
        omega
    apply (ih _ r inner).enlarge le_rfl
    rw [List.length_cons]; omega

theorem consume (q : Form F) (hq : formulaRank q + 1 ≤ k)
    (B : Ctx) (p : Form (B ++ F)) (hp : formulaRank p ≤ k)
    (producer : Deduction Γ (witnesses F B p) k d)
    (body : Deduction (p :: extend Γ B) (lift q B) k d) :
    Deduction Γ q (k+4) (d+2*B.length+2) := by
  have useD : Deduction (extend Γ B) (p.imp (lift q B)) (k+4) (d+1) := by
    apply body.intro.enlarge _ le_rfl
    rw [formulaRank,rank_lift]
    omega
  exact ((collapse q hq B p hp useD).mp producer).enlarge (by omega) (by omega)

end Q5Bounds.Frontend.CodeInduction.Telescope
