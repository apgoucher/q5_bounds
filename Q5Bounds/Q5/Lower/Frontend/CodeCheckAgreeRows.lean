import Q5Bounds.Q5.Lower.Frontend.CodeDecideRows

/-! # Comparing check graphs at a common child

Given t in the first output, the first graph supplies b in the input
and a checked child u tagged by t. Specializing the second row of the
other graph at this b gives a checked child v whose every tag belongs
to the second output. Equality of the two children moves this particular
tag from u to v. No choice of an empty set or uniqueness of tags is needed.

The good graph and its entry are both projections of open hypotheses,
so each costs 24. Reusing the graph checks a child in 60 steps, inside
the 512 allowed by the induction hypothesis. The latter yields equality
at height 1024. Substitution in the tag and one application of the
second row then give membership within height 2049. -/
noncomputable section
namespace Q5Bounds.Frontend.SetProof.Decide
open Q5Bounds.Q5.Lower
open LaverWA0 VonNeumannArithmetic
open CodeInduction
open SetArithmetic (rename two)
open GraphKit (depth depth_rename depth_and depth_ex)
open Force
open private Line.rename_and from Q5Bounds.Q5.Lower.Frontend.CodeLineTheory

variable {n m d k : Nat} {Γ : List (HF.Formula n)} {g a z b u v t : Fin n}

theorem CheckUnique.extAt (ext : Pf Γ (rename Fin.elim0 (PureZFCore.sentence .extensionality)) d)
    (y z : Fin n) :
    Pf Γ (.imp (.all (andF (.imp (.mem 0 y.succ) (.mem 0 z.succ))
      (.imp (.mem 0 z.succ) (.mem 0 y.succ)))) (.eq y z)) (d+4) :=
  ((ext.allE y).allE z).enlarge (of_decide_eq_true rfl) le_rfl

namespace Graph
open private specialise from Q5Bounds.Q5.Lower.Frontend.CodeDecideRows

def contributes (u z : Fin n) : HF.Formula n :=
  .all (.imp (tag u.succ 0) (.mem 0 z.succ))

theorem tagMap (f : Fin n → Fin m) (u t : Fin n) :
    rename f (tag u t) = tag (f u) (f t) := rfl

theorem contributesMap (f : Fin n → Fin m) (u z : Fin n) :
    rename f (contributes u z) = contributes (f u) (f z) := rfl

theorem contributesDepth (u z : Fin n) : depth (contributes u z) ≤ 100 := by
  have h := depth_rename (two u z) (contributes 0 1)
  rw [contributesMap] at h
  exact h.le.trans (by decide +kernel)

theorem supplies (h : Pf Γ (good g) 512) (r : Pf Γ (entry g a z) 512)
    (m : Pf Γ (.mem b a) 512) :
    Pf Γ (ex (andF (entry g.succ b.succ 0) (contributes 0 z.succ))) 550 := by
  rw [goodEq] at h
  change Pf Γ (.all (one g.succ 0)) 512 at h
  have p := specialise a h (room ((goodDepth g).trans (by decide)))
  rw [oneMap] at p
  change Pf Γ (one g a) 514 at p
  unfold one at p
  have q := specialise z p (room ((oneDepth g a).trans (by decide)))
  rw [rename,entryEq,rowsMap] at q
  change Pf Γ ((entry g a z).imp (rows g a z)) 516 at q
  have s : Pf Γ (secondRow g a z) 541 :=
    (ap q r).right (room ((rowsDepth g a z).trans (by decide)))
  have sm := rowsDepth g a z
  rw [rows,depth_and] at sm
  have ss : depth (secondRow g a z) ≤ 500 := by omega
  unfold secondRow at s
  have l := specialise b s (room ss)
  exact pad (ap l m) (by decide)

theorem childCheck (h : Pf Γ (good g) 24) (r : Pf Γ (entry g b u) 24) :
    Pf Γ (checkAt u b) 512 := by
  rw [checkEq]
  refine pad (Deriv.exI (d:=48) g ?_ ?_) (by decide)
  case refine_2 => exact room ((checkDepth u b).trans (by decide))
  rw [Line.rename_and,goodMap,entryEq]
  have hg := goodDepth g
  have hr := entDepth g b u
  exact h.andI r (room (by rw [depth_and]; omega))

theorem actTag (c : Pf Γ (contributes u z) 512) (h : Pf Γ (tag u t) d) :
    Pf Γ (.mem t z) (max 514 d + 1) := by
  unfold contributes at c
  have s := specialise t c (room ((contributesDepth u z).trans (by decide)))
  rw [rename,tagMap,rename] at s
  exact ap s h

theorem moveTag (E : Order.EqEnv Γ) (e : Pf Γ (.eq u v) d) (h : Pf Γ (tag u t) k) :
    Pf Γ (tag v t) (max d k + 1024) := by
  have he : ∀ i, Pf Γ (.eq (two u t i) (two v t i)) (d+2) := by
    refine Fin.cases ?_ (Fin.cases ?_ (fun i => i.elim0))
    · exact pad e (by omega)
    · exact pad (E.refl t) (by omega)
  have bound : depth (tag (0 : Fin 2) 1) ≤ 60 := by decide +kernel
  have s := E.substitute (tag (0 : Fin 2) 1) (bound.trans (by decide))
    (two u t) (two v t) he
  rw [tagMap,tagMap] at s
  exact pad (ap s h) (by omega)

end Graph
end Q5Bounds.Frontend.SetProof.Decide
end
