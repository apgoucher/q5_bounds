import Q5Bounds.Q5.Lower.MatrixEvalComplete
import Q5Bounds.Q5.Lower.MatrixEvalLimit

/-! A common finite bound suffices for all the row checks.
An occupied row is below the table length, and each component of
its address is at most the address. Checking the residue also needs
the dividend. The modulus and intermediate products may be larger. -/
namespace Q5Bounds.Q5.Lower.MatrixEval.Table
open Coding

def body : P :=
  .both testTerms (.both testFormulas (f (.var 1) (pair (.var 0) z) one))

private theorem limited_row (L : Nat) (ρ : Nat → Nat) (k : Nat) (p s w : E) :
    (row k p s w).limited L ρ ↔
    pair k (pair (p.eval ρ) (pair (s.eval ρ) (w.eval ρ))) < ρ 2 ∧
      ∃ q, q < L ∧ ρ 3 = q * (ρ 4 * (pair k (pair (p.eval (extend ρ 11 q))
        (pair (s.eval (extend ρ 11 q)) (w.eval (extend ρ 11 q)))) + 1) + 1) + 1 := by rfl

variable {L l d : Nat}

private theorem quotient (hd : d < L) (b : Nat) :
    (∃ q, q < L ∧ d = q * (b + 1) + 1) ↔ ∃ q, d = q * (b + 1) + 1 := by
  constructor
  · rintro ⟨q,_,e⟩; exact ⟨q,e⟩
  · rintro ⟨q,e⟩
    have h : q ≤ q * (b + 1) := Nat.le_mul_of_pos_right q (Nat.succ_pos b)
    exact ⟨q,by omega,e⟩

private theorem all2 {R P Q : Nat → Nat → Prop}
    (cover : ∀ a b, R a b → a < L ∧ b < L)
    (eq : ∀ a b, P a b ↔ Q a b) :
    (∀ a < L, ∀ b < L, R a b → P a b) ↔ ∀ a b, R a b → Q a b := by
  constructor
  · intro h a b r
    obtain ⟨i,j⟩ := cover a b r
    exact (eq a b).mp (h a i b j r)
  · exact fun h a _ b _ r => (eq a b).mpr (h a b r)

private theorem all3 {R P Q : Nat → Nat → Nat → Prop}
    (cover : ∀ x a b, R x a b → x < L ∧ a < L ∧ b < L)
    (eq : ∀ x a b, P x a b ↔ Q x a b) :
    (∀ x < L, ∀ a < L, ∀ b < L, R x a b → P x a b) ↔ ∀ x a b, R x a b → Q x a b := by
  constructor
  · intro h x a b r
    obtain ⟨i,j,k⟩ := cover x a b r
    exact (eq x a b).mp (h x i a j b k r)
  · exact fun h x _ a _ b _ r => (eq x a b).mpr (h x a b r)

private theorem all4 {R P Q : Nat → Nat → Nat → Nat → Prop}
    (cover : ∀ x y a b, R x y a b → x < L ∧ y < L ∧ a < L ∧ b < L)
    (eq : ∀ x y a b, P x y a b ↔ Q x y a b) :
    (∀ x < L, ∀ y < L, ∀ a < L, ∀ b < L, R x y a b → P x y a b) ↔
      ∀ x y a b, R x y a b → Q x y a b := by
  constructor
  · intro h x y a b r
    obtain ⟨i,j,k,n⟩ := cover x y a b r
    exact (eq x y a b).mp (h x i y j a k b n r)
  · exact fun h x _ y _ a _ b _ r => (eq x y a b).mpr (h x y a b r)

private theorem some1 {R P Q : Nat → Prop}
    (cover : ∀ w, R w → w < L)
    (eq : ∀ w < L, P w ↔ Q w) :
    (∃ w, w < L ∧ R w ∧ P w) ↔ ∃ w, R w ∧ Q w := by
  constructor
  · rintro ⟨w,l,r,h⟩; exact ⟨w,r,(eq w l).mp h⟩
  · rintro ⟨w,r,h⟩; exact ⟨w,cover w r,r,(eq w (cover w r)).mpr h⟩

private theorem some2 {R P : Nat → Nat → Prop}
    (cover : ∀ u v, R u v → P u v → u < L ∧ v < L) :
    (∃ u, u < L ∧ ∃ v, v < L ∧ R u v ∧ P u v) ↔ ∃ u v, R u v ∧ P u v := by
  constructor
  · rintro ⟨u,_,v,_,r,h⟩; exact ⟨u,v,r,h⟩
  · rintro ⟨u,v,r,h⟩
    obtain ⟨i,j⟩ := cover u v r h
    exact ⟨u,i,v,j,r,h⟩

private theorem some_child {w : Nat} (hw : w < L) (C : Nat → Prop) :
    (∃ i, i < L ∧ i < w ∧ C i) ↔ ∃ i, i < w ∧ C i := by
  constructor
  · rintro ⟨i,_,l,h⟩; exact ⟨i,l,h⟩
  · rintro ⟨i,l,h⟩; exact ⟨i,l.trans hw,l,h⟩

private theorem all_children {w : Nat} (hw : w < L) (C : Nat → Prop) :
    (∀ i < L, i < w → C i) ↔ ∀ i, i < w → C i :=
  ⟨fun h i l => h i (l.trans hw) l,fun h i _ l => h i l⟩

private theorem below_left {x a b : Nat} (h : x ≤ a) : x ≤ pair a b :=
  h.trans (Nat.left_le_pair _ _)
private theorem below_right {x a b : Nat} (h : x ≤ b) : x ≤ pair a b :=
  h.trans (Nat.right_le_pair _ _)

local syntax "component" : tactic
macro_rules
  | `(tactic| component) => `(tactic|
    first
    | exact le_rfl
    | exact Nat.le_succ _
    | (apply below_left; component)
    | (apply below_right; component))

set_option maxHeartbeats 1800000 in
theorem limited_iff (ρ : Nat → Nat) (l d m L : Nat) (hl : l < L) (hd : d < L) :
    body.limited L (context ρ l d m) ↔ body.eval (context ρ l d m) := by
  simp (config := { decide := true }) only [body,testTerms,testFormulas,t,f,tm,atom,connective,
    allChildren,someChild,binder,context,unary,two,under,out,both,x,y,a,b,u,v,yes,z,
    row_eval,limited_row,plus,times,one,op,binary,exCode,allCode,ltCode,bvar,succ,zero,app,equal,quant,
    P.eval,P.limited,E.eval,Op.eval,pair_eval,num_eval,extend,if_true,if_false,quotient hd]
  repeat' first | rfl | apply and_congr
  all_goals first | apply all4 | apply all3 | apply all2
  all_goals
    intros
    first
    | rfl
    | (apply some2; intro _ _ r h; exact ⟨Nat.lt_of_le_of_lt
        (below_right (below_right (below_right le_rfl))) (r.1.trans hl),
        Nat.lt_of_le_of_lt (below_right (below_right (below_right le_rfl))) (h.1.1.trans hl)⟩)
    | (apply some1
       · intro _ r
         exact Nat.lt_of_le_of_lt (below_right (below_right (below_right le_rfl))) (r.1.trans hl)
       · intro w small
         first | rfl | simp only [some_child small,all_children small])
    | (rename_i r
       have lo := Nat.lt_trans r.1 hl
       repeat' apply And.intro
       all_goals apply Nat.lt_of_le_of_lt _ lo; component)

theorem finite_spec {ρ : Nat → Nat} :
    accept.eval ρ ↔ ∃ l d m L, l < L ∧ d < L ∧ body.limited L (context ρ l d m) := by
  constructor
  · rintro ⟨l,d,m,h⟩
    have lt : l < l + d + 1 := by omega
    have dt : d < l + d + 1 := by omega
    exact ⟨l,d,m,_,lt,dt,(limited_iff ρ l d m _ lt dt).mpr h⟩
  · rintro ⟨l,d,m,L,lt,dt,h⟩
    exact ⟨l,d,m,(limited_iff ρ l d m L lt dt).mp h⟩

end Q5Bounds.Q5.Lower.MatrixEval.Table
