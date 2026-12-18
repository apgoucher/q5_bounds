import Q5Bounds.Q5.Lower.Frontend.CodeNumeralGround
import Q5Bounds.Q5.Lower.Frontend.CodeOrderDecode

/-! # Equality of the outputs of two Kuratowski pair constructions

For fixed coordinates the two doubleton predicates give the same
membership test at every fresh argument. Compose their forward and
backward implications and use Extensionality. To compare doubletons
of equal coordinates, first substitute in the predicate on the left.
At height d for the coordinate equalities this costs d + 156 and
Extensionality raises the bound to d + 220.

Opening both Kuratowski pair predicates gives two singleton tests,
two doubleton tests and two outer doubletons. Compare the inner tests
in parallel, then use these equalities on the outer tests. Four witness
eliminations add 192, giving d + 632. The two outer sets can coincide
with other parameters and the inner sets can coincide with one another. -/
noncomputable section
namespace Q5Bounds.Frontend.SetProof.Decide.Graph
open Q5Bounds.Q5.Lower
open LaverWA0 VonNeumannArithmetic
open SetArithmetic (rename three)
open GraphKit (depth)
open Force

variable {n m d e : Nat} {Γ : List (HF.Formula n)} {Δ : List (HF.Formula m)}
    {x y u v w t p a b : Fin n} {f : Fin n → Fin m}

private theorem doubleIncl (l : Pf Γ (doubleton x y t) d)
    (r : Pf Γ (doubleton x y p) e) (w : Fin n) :
    Pf Γ (.imp (.mem w t) (.mem w p)) (max d e + 30) := by
  let q := orF (.eq w x) (.eq w y)
  have atW {s : Fin n} {k : Nat} (h : Pf Γ (doubleton x y s) k) :
      Pf Γ (andF (.imp (.mem w s) q) (.imp q (.mem w s))) (k+2) :=
    (h.allE w).enlarge (of_decide_eq_true rfl) le_rfl
  let M := HF.Formula.mem w t
  have h : Pf (M :: Γ) M 0 := get List.mem_cons_self
  have out := Order.extra M ((atW l).left (of_decide_eq_true rfl))
  have back := Order.extra M ((atW r).right (of_decide_eq_true rfl))
  exact (ap back (ap out h)).impI.enlarge (of_decide_eq_true rfl) (by omega)

theorem sameDouble (s : GroundNaturals Γ) (l : Pf Γ (doubleton x y t) d)
    (r : Pf Γ (doubleton x y p) e) : Pf Γ (.eq t p) (max d e + 64) := by
  have l' : Pf (Γ.map (rename Fin.succ)) (doubleton x.succ y.succ t.succ) d :=
    l.subst Fin.succ
  have r' : Pf (Γ.map (rename Fin.succ)) (doubleton x.succ y.succ p.succ) e :=
    r.subst Fin.succ
  have both := (doubleIncl l' r' 0).andI (doubleIncl r' l' 0) (of_decide_eq_true rfl)
  have ext := CheckUnique.extAt (get (d:=0) s.ext) t p
  exact pad (ap ext ((Deriv.allI (Δ:=Γ) both).enlarge (of_decide_eq_true rfl) le_rfl)) (by omega)

private theorem renDouble (f : Fin n → Fin m) (x y t : Fin n) :
    rename f (doubleton x y t) = doubleton (f x) (f y) (f t) := rfl

theorem doubleCongr (s : GroundNaturals Γ) (l : Pf Γ (doubleton x y t) 48)
    (r : Pf Γ (doubleton u v p) 48) (exu : Pf Γ (.eq x u) d) (eyv : Pf Γ (.eq y v) d) :
    Pf Γ (.eq t p) (d+220) := by
  have k : ∀ i, Pf Γ (.eq (three x y t i) (three u v t i)) (d+2) :=
    Fin.cases (pad exu (by omega)) (Fin.cases (pad eyv (by omega))
      (Fin.cases (pad (s.eq.refl t) (by omega)) (fun i => i.elim0)))
  have cost : depth (doubleton (0 : Fin 3) 1 2) = 7 := rfl
  have move := s.eq.substitute (doubleton (0 : Fin 3) 1 2) (by rw [cost]; decide)
    (three x y t) (three u v t) k
  rw [renDouble,renDouble,cost] at move
  exact pad (sameDouble s (ap move l) r) (by omega)

open private Order.witnesses Order.scope Order.partsOf
  from Q5Bounds.Q5.Lower.Frontend.CodeOrderDecode

private theorem openParts (h : Pf Γ (ordered x y w) 24)
    (body : let Θ := Order.scope Γ x y w
      Force.extend (Fin.succ ∘ Fin.succ) Γ Θ →
      Order.Parts Θ x.succ.succ y.succ.succ w.succ.succ 1 0 →
      Pf Θ (.eq a.succ.succ b.succ.succ) d) :
    Pf Γ (.eq a b) (d+96) := by
  let P := Order.witnesses x y w
  let Δ := ex P :: Γ.map (rename Fin.succ)
  have i := comp (Atoms.Mem.bind (Γ:=Γ) (a:=ex P)) (Atoms.Mem.bind (a:=P))
  have m : Pf Δ (ex P) 0 := get List.mem_cons_self
  have r := body i (Order.partsOf List.mem_cons_self)
  have k := m.exE (q:=.eq a.succ b.succ) r (of_decide_eq_true rfl) (of_decide_eq_true rfl)
  exact pad (h.exE (q:=.eq a b) k (of_decide_eq_true rfl) (of_decide_eq_true rfl)) (by omega)

private theorem carryParts (i : Force.extend f Γ Δ) (h : Order.Parts Γ x y t a b) :
    Order.Parts Δ (f x) (f y) (f t) (f a) (f b) :=
  ⟨carry i h.singleton,carry i h.both,carry i h.outer⟩

theorem orderedCongr (s : GroundNaturals Γ) (l : Pf Γ (ordered x y t) 24)
    (r : Pf Γ (ordered u v p) 24) (exu : Pf Γ (.eq x u) d) (eyv : Pf Γ (.eq y v) d) :
    Pf Γ (.eq t p) (d+632) := by
  apply openParts (d:=d+536) l
  intro Δ i left
  have r' := carry i r
  rw [orderedEq] at r'
  apply openParts (d:=d+440) r'
  intro Θ j right
  have k := comp i j
  have E := s.map k
  have old := carryParts j left
  have x' : Pf Θ (.eq _ _) d := carry k exu
  have y' : Pf Θ (.eq _ _) d := carry k eyv
  have single := doubleCongr E old.singleton right.singleton x' x'
  have both := doubleCongr E old.both right.both x' y'
  exact doubleCongr E old.outer right.outer single both

end Q5Bounds.Frontend.SetProof.Decide.Graph
end
