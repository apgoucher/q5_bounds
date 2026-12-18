import Q5Bounds.Q5.Lower.Frontend.ForcingGraphOrdinalBase
import Q5Bounds.Q5.Lower.Frontend.CodeDecideInput
import Q5Bounds.Q5.Lower.Frontend.CodePathSeparate
import Q5Bounds.Q5.Lower.Frontend.CodeNumberSetup

/-! # The exact natural numbers from an inductive set

Separate the predicate number on the seed X. For the reverse direction
of the defining equivalence, specialize the universal property of a
number at X itself.
-/
noncomputable section
namespace Q5Bounds.Frontend.SetProof.Order.Compose.Joint.Simple
open Q5Bounds.Q5.Lower
open LaverWA0 VonNeumannArithmetic
open CodeInduction
open Force (Pf K get ap pad)
open SetArithmetic (rename)
open private Line.rename_comp from Q5Bounds.Q5.Lower.Frontend.CodeLineTheory
open private LaverWA0.VonNeumannArithmetic.inductiveSet from Q5Bounds.Theory.VonNeumannArithmetic
variable {n : Nat} {Γ : List (HF.Formula n)} {X W x : Fin n}

private def slice (X W : Fin n) : HF.Formula n :=
  .all (iffF (.mem 0 W.succ) (andF (.mem 0 X.succ) (number 0)))

open GraphKit (depth depth_and depth_ex)
private theorem nDepth (x : Fin n) : depth (number x) = 19 := rfl
private theorem iDepth (x : Fin n) : depth (LaverWA0.VonNeumannArithmetic.inductiveSet x) = 17 := rfl
local macro "tiny" : tactic => `(tactic| (simp only [price, slice, Decide.numbers, iffF, depth_ex, depth_and, nDepth, iDepth, depth]; decide))

private theorem sliceAt (h : Pf Γ (LaverWA0.VonNeumannArithmetic.inductiveSet X) 0)
    (s : Pf Γ (slice X W) 0) (x : Fin n) :
    Pf Γ (iffF (.mem x W) (number x)) 90 := by
  have a : Pf Γ (iffF (.mem x W) (andF (.mem x X) (number x))) 2 :=
    (s.allE x).enlarge (max_le le_rfl (by tiny)) le_rfl
  have l : Pf Γ ((HF.Formula.mem x W).imp (number x)) 53 := by
    have p := ap (extra (.mem x W) (a.left (by tiny)))
      (get (d:=0) List.mem_cons_self)
    exact (p.right (by tiny)).impI.enlarge (by tiny) le_rfl
  have r : Pf Γ ((number x).imp (.mem x W)) 64 := by
    have p : Pf (number x :: Γ) (number x) 0 := get List.mem_cons_self
    have q : Pf (number x :: Γ) ((LaverWA0.VonNeumannArithmetic.inductiveSet X).imp (.mem x X)) 2 :=
      (p.allE X).enlarge (max_le le_rfl (by tiny)) le_rfl
    have b := (ap q (extra _ h)).andI p (by tiny)
    have i := ap (extra (number x) (a.right (by tiny))) b
    exact i.impI.enlarge (by tiny) (by decide)
  exact pad (l.andI r (by tiny)) (by decide)

private theorem exactSlice (h : Pf Γ (LaverWA0.VonNeumannArithmetic.inductiveSet X) 0) (s : Pf Γ (slice X W) 0) :
    Pf Γ (Decide.numbers W) 94 := by
  have i : Pf (Γ.map (rename Fin.succ)) (LaverWA0.VonNeumannArithmetic.inductiveSet X.succ) 0 := h.subst Fin.succ
  have c : Pf (Γ.map (rename Fin.succ)) (slice X.succ W.succ) 0 := s.subst Fin.succ
  exact (sliceAt i c 0).allI.enlarge (by tiny) le_rfl

private theorem fromInductive (h : Pf Γ (LaverWA0.VonNeumannArithmetic.inductiveSet X) 0)
    (s : closed n (PathSeparate.sepF (number (0 : Fin 1))) ∈ Γ) :
    Pf Γ (ex (Decide.numbers 0)) 154 := by
  have p : Pf Γ (ex (slice X.succ 0)) 2 :=
    PathSeparate.reopen (number (0 : Fin 1)) (by decide) (by decide +kernel) X Fin.elim0 s
  let Q := slice X.succ 0
  have b : Pf (Q :: Γ.map (rename Fin.succ)) (LaverWA0.VonNeumannArithmetic.inductiveSet X.succ) 0 :=
    extra Q (h.subst Fin.succ)
  have q := exactSlice (W:=0) b (get List.mem_cons_self)
  exact p.exE (q.exFresh (by tiny)) (by tiny)
    (by tiny)

theorem omegaOf (h : Pf Γ (closed n NumberSetup.seed) 0)
    (s : closed n (PathSeparate.sepF (number (0 : Fin 1))) ∈ Γ) :
    Pf Γ (ex (Decide.numbers 0)) 400 := by
  change Pf Γ (ex (LaverWA0.VonNeumannArithmetic.inductiveSet 0)) 0 at h
  let Q := LaverWA0.VonNeumannArithmetic.inductiveSet (0 : Fin (n+1))
  have i := added Q Γ
  have w := i _ s
  rw [closed,Line.rename_comp,show Fin.succ ∘ (Fin.elim0 : Fin 0 → Fin n) = Fin.elim0
    from funext (fun t => t.elim0)] at w
  have p := fromInductive (X:=0) (get List.mem_cons_self) w
  exact pad (h.exE (q:=ex (Decide.numbers 0)) (e:=154) p (by tiny)
    (by tiny)) (by decide)

end Q5Bounds.Frontend.SetProof.Order.Compose.Joint.Simple
end
