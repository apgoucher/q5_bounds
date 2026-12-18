import Q5Bounds.Q5.Lower.Frontend.CodeRowUnarySubstCode
import Q5Bounds.Q5.Lower.Frontend.CodeRowLogicReflMember

/-! # Reading one of the five substitution fields -/
noncomputable section
namespace Q5Bounds.Frontend.SetProof.Row.Unary.Subst.Finite
open Q5Bounds.Q5.Lower
open LaverWA0 VonNeumannArithmetic
open CodeInduction Source.Forcing
open Source.Forcing.Arithmetic.Test (pairF)
open SetArithmetic (rename)
open GraphKit (depth depth_and depth_rename)
open Strong (Pf get carry fit room ap pad)
open Row.Rejection.Probe.Logic.Special.Alignment (index indexMap Address)
open private MP.parts from Q5Bounds.Q5.Lower.Frontend.CodeRowMPInversion
open private Line.rename_and Line.rename_pair Line.rename_comp
  from Q5Bounds.Q5.Lower.Frontend.CodeLineTheory
variable {n m j d e : Nat} {Γ : List (HF.Formula n)}
  {i U T D N v z x y p h r w : Fin n}

theorem heightBound (j : Nat) : height j ≤ 196 := by
  match j with
  | 0 | 1 | 2 | 3 | _+4 => exact of_decide_eq_true rfl

theorem fieldBound (j : Nat) (U T D N v z x y : Fin n) :
    depth (field j U T D N v z x y) ≤ 196 := (fieldSize ..).trans (heightBound _)

theorem indexBound (hj : j ≤ 4) (i U T D N v : Fin n) : depth (atIndex j i U T D N v) ≤ 200 := by
  have := heightBound j
  exact (atIndexSize hj ..).trans (by omega)

theorem unpack (pr : Pf Γ (pairF N v p) e) (src : Pf Γ (member i U T D p) d) :
    Pf Γ (fields i U T D N v) (max d e+10) := by
  have sz := memberSize i U T D p
  have u := (src.allE N).enlarge (max_le le_rfl (fit (sz.trans (by decide)))) le_rfl
  rw [rename] at u
  rw [member,depth] at sz
  have a := (u.allE v).enlarge (max_le le_rfl (fit (by
    rw [depth,depth_rename]
    rw [depth] at sz
    omega))) le_rfl
  rw [Line.rename_comp,rename,Line.rename_pair,fieldsMap] at a
  exact pad (ap a pr) (by omega)

theorem select (hj : j ≤ 4) (src : Pf Γ (fields i U T D N v) d) :
    Pf Γ (atIndex j i U T D N v) (d+96) := by
  have a := MP.parts src ((fieldsSize i U T D N v).trans (by decide))
  have b := MP.parts a.2.1 a.2.2.2
  have c := MP.parts b.2.1 b.2.2.2
  have k := MP.parts c.2.1 c.2.2.2
  rcases show j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3 ∨ j = 4 by omega with rfl|rfl|rfl|rfl|rfl
  · exact pad b.1 (by omega)
  · exact pad a.1 (by omega)
  · exact k.1
  · exact k.2.1
  exact pad c.1 (by omega)

theorem decode (hj : j ≤ 4) (q : Address Γ j i z x y h r w)
    (src : Pf Γ (atIndex j i U T D N v) d) :
    Pf Γ (field j U T D N v z x y) (d+200) := by
  have sz := indexBound hj i U T D N v
  have u := (src.allE z).enlarge (max_le le_rfl (fit (sz.trans (by decide)))) le_rfl
  rw [rename] at u
  simp only [atIndex,depth] at sz
  have v' := (u.allE x).enlarge (max_le le_rfl (fit (by
    simp only [depth,depth_rename]
    omega))) le_rfl
  rw [Line.rename_comp,rename] at v'
  have e := (v'.allE y).enlarge (max_le le_rfl (fit (by
    simp only [depth,depth_rename]
    omega))) le_rfl
  rw [Line.rename_comp,rename,indexMap,fieldMap] at e
  exact pad (ap e (q.readUpTo hj)) (by omega)

theorem toRow (hj : j ≤ 4) (q : Address Γ j i z x y h r w)
    (pr : Pf Γ (pairF N v p) e) (src : Pf Γ (member i U T D p) d) :
    Pf Γ (field j U T D N v z x y) (max d e + 306) :=
  decode hj q (select hj (unpack pr src))

end Q5Bounds.Frontend.SetProof.Row.Unary.Subst.Finite
end
