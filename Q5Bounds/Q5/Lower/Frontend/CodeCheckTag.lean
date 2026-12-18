import Q5Bounds.Q5.Lower.Frontend.CodeCheckTagPairs
import Q5Bounds.Q5.Lower.Frontend.CodeSetOrderPairs

/-! # Existence and uniqueness of empty tags

Two tags of y exhibit ordered pairs whose second coordinates are both
empty. The empty witnesses agree by sameZero, and the first coordinates
agree by reflexivity. Apply orderedCongr to identify the tags themselves.
For existence open a single empty witness, pair it with y and use that
pair as the tag. The tag formula retains its own empty witness. -/
noncomputable section
namespace Q5Bounds.Frontend.SetProof.Decide.Graph
open Q5Bounds.Q5.Lower
open LaverWA0 VonNeumannArithmetic
open SetArithmetic (rename)
open Force

variable {n d e : Nat} {Γ : List (HF.Formula n)} {y t p c : Fin n}

theorem tagAgreement (s : GroundNaturals Γ) (u : Pf Γ (tag y t) e)
    (v : Pf Γ (tag y p) d) : Pf Γ (.eq t p) (max e (max d 972 + 48) + 48) := by
  let P := andF (empty 0) (ordered y.succ 0 t.succ)
  let Δ := P :: Γ.map (rename Fin.succ)
  let Q := andF (empty 0) (ordered y.succ.succ 0 p.succ.succ)
  let Θ := Q :: Δ.map (rename Fin.succ)
  have i := Atoms.Mem.bind (Γ:=Γ) (a:=P)
  have j := Atoms.Mem.bind (Γ:=Δ) (a:=Q)
  have E := s.map (comp i j)
  have l : Pf Θ (andF (empty 1) (ordered y.succ.succ 1 t.succ.succ)) 0 :=
    carry j (get (u:=P) List.mem_cons_self)
  have r : Pf Θ Q 0 := get List.mem_cons_self
  have z := E.sameZero (l.left (of_decide_eq_true rfl)) (r.left (of_decide_eq_true rfl))
  have pair := orderedCongr (d:=340) E (l.right (of_decide_eq_true rfl)) (r.right (of_decide_eq_true rfl))
    (pad (E.eq.refl y.succ.succ) (by decide)) z
  have r' : Pf Δ (ex Q) d := carry i v
  have body := r'.exE (q:=.eq t.succ p.succ) pair (of_decide_eq_true rfl) (of_decide_eq_true rfl)
  exact u.exE (q:=.eq t p) body (of_decide_eq_true rfl) (of_decide_eq_true rfl)

theorem tagUnique (s : GroundNaturals Γ) (u : Pf Γ (tag y t) 0)
    (v : Pf Γ (tag y p) d) : Pf Γ (.eq t p) (d+8192) :=
  pad (tagAgreement s u v) (by omega)

theorem tagIntro (z : Pf Γ (empty c) d) (o : Pf Γ (ordered y c t) e) :
    Pf Γ (tag y t) (max d e + 36) := by
  exact Deriv.exI c (z.andI o (of_decide_eq_true rfl)) (of_decide_eq_true rfl)

theorem tagFromEmpty (pair : Order.pairLaw n ∈ Γ) (e : Pf Γ (empty c) 0) (y : Fin n) :
    Pf Γ (ex (tag y.succ 0)) 276 := by
  let P := ordered y.succ c.succ 0
  let Δ := P :: Γ.map (rename Fin.succ)
  have i := Atoms.Mem.bind (Γ:=Γ) (a:=P)
  have l : Pf Δ (empty c.succ) 0 := carry i e
  have r : Pf Δ P 0 := get List.mem_cons_self
  have m := tagIntro l r
  exact (Order.makePairs pair y c).exE (q:=ex (tag y.succ 0))
    (m.exFresh (of_decide_eq_true rfl)) (of_decide_eq_true rfl) (of_decide_eq_true rfl)

theorem tagExists (s : GroundNaturals Γ) (pair : Order.pairLaw n ∈ Γ) (y : Fin n) :
    Pf Γ (ex (tag y.succ 0)) 560 := by
  let P := empty (0 : Fin (n+1))
  let Δ := P :: Γ.map (rename Fin.succ)
  have pp : Order.pairLaw (n+1) ∈ Δ := .tail _ (List.mem_map_of_mem (f:=rename Fin.succ) pair)
  have l : Pf Δ P 0 := get List.mem_cons_self
  exact (NumberCases.obtainZero s.seed).exE (q:=ex (tag y.succ 0))
    (tagFromEmpty pp l y.succ) (of_decide_eq_true rfl) (of_decide_eq_true rfl)

end Q5Bounds.Frontend.SetProof.Decide.Graph
end
