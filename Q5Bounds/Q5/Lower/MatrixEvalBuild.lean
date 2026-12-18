import Q5Bounds.Q5.Lower.MatrixEvalTable

/-! Finite tables can be extended by a locally justified row, and
tables for the two arguments of a connective can be combined by union. -/
namespace Q5Bounds.Q5.Lower.MatrixEval
open Coding

namespace Build
def tm (x a b : Nat) := address 0 x a b
def fm (x a b : Nat) := address 1 x a b

inductive Step (s : List Nat) : Nat → Prop where
  | here {x a : Nat} : Step s (tm (bvar 0) (pair x a) x)
  | there {i x a b : Nat} : tm (bvar i) a b ∈ s → Step s (tm (bvar (i+1)) (pair x a) b)
  | zero {a} : Step s (tm (zero Nat) a 0)
  | succ {x a u} : tm x a u ∈ s → Step s (tm (succ x) a (u+1))
  | add {x y a u v} : tm x a u ∈ s → tm y a v ∈ s → Step s (tm (binary 2 x y) a (u+v))
  | mul {x y a u v} : tm x a u ∈ s → tm y a v ∈ s → Step s (tm (binary 3 x y) a (u*v))
  | top {a} : Step s (fm (pair 1 0) a 1)
  | bot {a} : Step s (fm (pair 0 0) a 0)
  | eq {x y a u v b} : tm x a u ∈ s → tm y a v ∈ s → (b = 1 ↔ u = v) → Step s (fm (equal x y) a b)
  | lt {x y a u v b} : tm x (pair 0 a) u ∈ s → tm y (pair 0 a) v ∈ s →
    (b = 1 ↔ u < v) → Step s (fm (ltCode x y) a b)
  | neg {x a u b} : fm x a u ∈ s → (b = 1 ↔ ¬u = 1) → Step s (fm (pair 4 x) a b)
  | and {x y a u v b} : fm x a u ∈ s → fm y a v ∈ s →
    (b = 1 ↔ u = 1 ∧ v = 1) → Step s (fm (op 5 x y) a b)
  | or {x y a u v b} : fm x a u ∈ s → fm y a v ∈ s →
    (b = 1 ↔ u = 1 ∨ v = 1) → Step s (fm (op 6 x y) a b)
  | imp {x y a u v b} : fm x a u ∈ s → fm y a v ∈ s →
    (b = 1 ↔ (u = 1 → v = 1)) → Step s (fm (op 7 x y) a b)
  | iff {x y a u v b} : fm x a u ∈ s → fm y a v ∈ s →
    (b = 1 ↔ (u = 1 ↔ v = 1)) → Step s (fm (op 8 x y) a b)
  | ex {t p a b w} : tm t (pair 0 (pair 0 a)) w ∈ s →
    (b = 1 → ∃ i, i < w ∧ fm p (pair i a) 1 ∈ s) →
    (¬ b = 1 → ∀ i, i < w → fm p (pair i a) 0 ∈ s) → Step s (fm (exCode t p) a b)
  | all {t p a b w} : tm t (pair 0 (pair 0 a)) w ∈ s →
    (b = 1 → ∀ i, i < w → fm p (pair i a) 1 ∈ s) →
    (¬ b = 1 → ∃ i, i < w ∧ fm p (pair i a) 0 ∈ s) → Step s (fm (allCode t p) a b)

def Good (s : List Nat) := ∀ r ∈ s, Step s r
def Can (r : Nat) := ∃ s, Good s ∧ r ∈ s
variable {s t : List Nat} {r x y : Nat}

theorem Step.mono (sub : s ⊆ t) (h : Step s r) : Step t r := by
  cases h with
  | here => exact .here
  | there p => exact .there (sub p)
  | zero => exact .zero
  | succ p => exact .succ (sub p)
  | add p q => exact .add (sub p) (sub q)
  | mul p q => exact .mul (sub p) (sub q)
  | top => exact .top
  | bot => exact .bot
  | eq p q e => exact .eq (sub p) (sub q) e
  | lt p q e => exact .lt (sub p) (sub q) e
  | neg p e => exact .neg (sub p) e
  | and p q e => exact .and (sub p) (sub q) e
  | or p q e => exact .or (sub p) (sub q) e
  | imp p q e => exact .imp (sub p) (sub q) e
  | iff p q e => exact .iff (sub p) (sub q) e
  | ex p a b =>
    refine .ex (sub p) ?_ (fun h i hi => sub (b h i hi))
    intro h
    obtain ⟨i,l,u⟩ := a h
    exact ⟨i,l,sub u⟩
  | all p a b =>
    refine .all (sub p) (fun h i hi => sub (a h i hi)) ?_
    intro h
    obtain ⟨i,l,u⟩ := b h
    exact ⟨i,l,sub u⟩

theorem Good.append (a : Good s) (b : Good t) : Good (s ++ t) := by
  intro r h
  rcases List.mem_append.mp h with l | r'
  · exact (a _ l).mono (fun _ => List.mem_append_left _)
  · exact (b _ r').mono (fun _ => List.mem_append_right _)

theorem insert (g : Good s) (st : Step s r) : Can r := by
  refine ⟨r::s,?_,List.mem_cons_self ..⟩
  intro i h
  have sub : s ⊆ r :: s := fun _ => List.mem_cons_of_mem _
  rcases List.mem_cons.mp h with rfl | l
  · exact st.mono sub
  · exact (g _ l).mono sub

theorem leaf (st : Step [] r) : Can r := insert (fun _ h => (List.not_mem_nil h).elim) st
theorem unary (l : Can x) (st : ∀ s, x ∈ s → Step s r) : Can r := by
  obtain ⟨s,g,h⟩ := l
  exact insert g (st s h)
theorem both (l : Can x) (m : Can y) (st : ∀ s, x ∈ s → y ∈ s → Step s r) : Can r := by
  obtain ⟨s,g,h⟩ := l
  obtain ⟨t,k,j⟩ := m
  exact insert (g.append k) (st _ (List.mem_append_left _ h) (List.mem_append_right _ j))

theorem many {w : Nat} (f : Nat → Nat) (inputs : ∀ i < w, Can (f i)) :
    ∃ s, Good s ∧ ∀ i < w, f i ∈ s := by
  induction w with
  | zero => exact ⟨[],fun _ h => (List.not_mem_nil h).elim,fun _ h => (Nat.not_lt_zero _ h).elim⟩
  | succ w ih =>
    obtain ⟨s,g,h⟩ := ih (fun i l => inputs i (Nat.lt_succ_of_lt l))
    obtain ⟨t,k,j⟩ := inputs w (Nat.lt_succ_self _)
    refine ⟨s ++ t,g.append k,?_⟩
    intro i l
    rcases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ l) with lt | rfl
    · exact List.mem_append_left _ (h i lt)
    · exact List.mem_append_right _ j

private theorem pair_eq (a b c d : Nat) : pair a b = pair c d ↔ a = c ∧ b = d :=
  Nat.pair_eq_pair
private theorem num_eq (a : Nat) : num (α := Nat) a = a := rfl

set_option maxHeartbeats 1400000 in
theorem Good.valid (g : Good s) : Valid (entry s 0) (entry s 1) := by
  constructor
  all_goals
    intros
    rename_i hit
    unfold entry at hit
    have st := g _ hit
    generalize he : address _ _ _ _ = r at st
    cases st <;> simp (config := { decide := true }) only [tm,fm,address,op,binary,exCode,
      allCode,ltCode,bvar,succ,zero,app,equal,quant,pair_eq,num_eq,true_and,false_and,and_true,
      and_false,and_assoc,Nat.zero_ne_add_one,Nat.succ_ne_zero,Nat.succ.injEq] at he
  all_goals
    obtain ⟨rfl,rfl,rfl,rfl⟩ := he
  · rfl
  · rename_i h; exact h
  · rfl
  · rename_i h; exact ⟨_,h,rfl⟩
  · rename_i h k; exact ⟨_,_,h,k,rfl⟩
  · rename_i h k; exact ⟨_,_,h,k,rfl⟩
  · rfl
  · exact Nat.zero_ne_one
  · rename_i h k e; exact ⟨_,_,h,k,e⟩
  · rename_i h k e; exact ⟨_,_,h,k,e⟩
  · rename_i h e; exact ⟨_,h,e⟩
  · rename_i h k e; exact ⟨_,_,h,k,e⟩
  · rename_i h k e; exact ⟨_,_,h,k,e⟩
  · rename_i h k e; exact ⟨_,_,h,k,e⟩
  · rename_i h k e; exact ⟨_,_,h,k,e⟩
  · rename_i h k e; exact ⟨_,h,k,e⟩
  · rename_i h k e; exact ⟨_,h,k,e⟩

end Build
end Q5Bounds.Q5.Lower.MatrixEval
