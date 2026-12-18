import Q5Bounds.Q5.Lower.MatrixEval
import Mathlib.Logic.Godel.GodelBetaFunction

/-! Representing a finite table by a single congruence test. -/
namespace Q5Bounds.Q5.Lower.MatrixEval
open Coding

def address (k p a b : Nat) := pair k (pair p (pair a b))
def entry (s : List Nat) (k : Nat) : Rows := fun p a b => address k p a b ∈ s

theorem finite_code (s : List Nat) : ∃ l d m, ∀ k, rows l d m k = entry s k := by
  let l := s.sum + 1
  let xs := List.ofFn (fun i : Fin l => if i.val ∈ s then 1 else 0)
  let n := Nat.unbeta xs
  let d := n.unpair.1
  let m := n.unpair.2
  have pos : 0 < m := by
    unfold m n Nat.unbeta
    rw [Nat.unpair_pair]
    exact Nat.factorial_pos _
  have hβ (i : Nat) (lt : i < l) :
      d % (m * (i+1) + 1) = if i ∈ s then 1 else 0 := by
    let j : Fin xs.length := ⟨i,by simpa only [xs,List.length_ofFn] using lt⟩
    have h := Nat.beta_unbeta_coe xs j
    change d % ((i+1) * m + 1) = xs[j] at h
    rw [Nat.mul_comm m,h]
    change xs[i]'(j.isLt) = _
    exact List.getElem_ofFn (f := fun i : Fin l => if i.val ∈ s then 1 else 0) j.isLt
  have aux (L : List Nat) (i : Nat) (h : i ∈ L) : i ≤ L.sum := by
    induction L with
    | nil => contradiction
    | cons x L ih =>
      rcases List.mem_cons.mp h with rfl | h
      · exact Nat.le_add_right ..
      · exact (ih h).trans (Nat.le_add_left ..)
  have bound (i : Nat) (h : i ∈ s) : i < l := Nat.lt_succ_of_le (aux s i h)
  refine ⟨l,d,m,?_⟩
  intro k
  funext p a b
  apply propext
  let r := address k p a b
  change (r < l ∧ ∃ q, d = q * (m * (r+1) + 1) + 1) ↔ r ∈ s
  constructor
  · rintro ⟨lt,q,e⟩
    have rem := hβ r lt
    have gt : 1 < m * (r+1) + 1 := Nat.succ_lt_succ (Nat.mul_pos pos (Nat.succ_pos _))
    rw [e,Nat.add_comm,Nat.add_mul_mod_self_right,Nat.mod_eq_of_lt gt] at rem
    split at rem
    · assumption
    · exact (Nat.one_ne_zero rem).elim
  · intro h
    have rem := hβ r (bound _ h)
    rw [if_pos h] at rem
    refine ⟨bound _ h,d / (m * (r+1) + 1),?_⟩
    exact ((Nat.div_add_mod d (m * (r+1)+1)).symm.trans
      (congrArg₂ Nat.add (Nat.mul_comm ..) rem))

namespace Table

set_option maxHeartbeats 1400000 in
theorem from_valid (ρ : Nat → Nat) {l d m : Nat}
    (ok : Valid (rows l d m 0) (rows l d m 1)) :
    testTerms.eval (context ρ l d m) ∧ testFormulas.eval (context ρ l d m) := by
  simp (config := { decide := true }) only [testTerms,testFormulas,t,f,tm,atom,connective,
    allChildren,someChild,binder,context,unary,two,under,out,both,x,y,a,b,u,v,yes,z,
    row_eval,plus,times,one,op,binary,exCode,allCode,ltCode,bvar,succ,zero,app,equal,quant,
    P.eval,E.eval,Op.eval,pair_eval,num_eval,extend,if_true,if_false]
  exact ⟨⟨ok.here,ok.there,ok.zero,ok.succ,ok.add,ok.mul⟩,ok.top,ok.bot,ok.eq,ok.lt,ok.neg,
    ok.and,ok.or,ok.imp,ok.iff,ok.ex,ok.all⟩

theorem from_list (ρ : Nat → Nat) {s : List Nat} (ok : Valid (entry s 0) (entry s 1))
    (hit : entry s 1 (ρ 1) (pair (ρ 0) 0) 1) : accept.eval ρ := by
  obtain ⟨l,d,m,h⟩ := finite_code s
  rw [← h 0,← h 1] at ok
  rw [← h 1] at hit
  have valid := from_valid ρ ok
  exact ⟨l,d,m,valid.1,valid.2,hit⟩

end Table

end Q5Bounds.Q5.Lower.MatrixEval
