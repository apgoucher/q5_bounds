import Q5Bounds.Q5.Lower.Frontend.CodeDecideGraph

/-! # Reading and relabelling a row of a good check graph -/
noncomputable section
namespace Q5Bounds.Frontend.SetProof.Decide
open Q5Bounds.Q5.Lower
open LaverWA0 VonNeumannArithmetic
open CodeInduction
open Q5Bounds.Choice.SetForcing
open Superhuge.GroundTransfer
open SetArithmetic (rename two three)
open GraphKit (depth depth_rename depth_and depth_ex)
open Atoms.EqLogic (memAt eqAt carryActive carryEq)
open Force

variable {n m d e : Nat} {Γ : List (HF.Formula n)} {Δ : List (HF.Formula m)}
    {w : Site n} {p x t y a U z q : Fin n} {f : Fin n → Fin m}

open private Line.rename_and from Q5Bounds.Q5.Lower.Frontend.CodeLineTheory

namespace Graph
variable {g b c u : Fin n}

def one (g a : Fin n) : HF.Formula n :=
  .all (.imp (entry g.succ a.succ 0) (rows g.succ a.succ 0))

theorem oneMap (f : Fin n → Fin m) (g a : Fin n) :
    rename f (one g a) = one (f g) (f a) := rfl

theorem rowsMap (f : Fin n → Fin m) (g a z : Fin n) :
    rename f (rows g a z) = rows (f g) (f a) (f z) := rfl

theorem reasonMap (f : Fin n → Fin m) (g a t : Fin n) :
    rename f (reason g a t) = reason (f g) (f a) (f t) := rfl

private theorem specialise {u : HF.Formula (n+1)} (x : Fin n)
    (h : Pf Γ (.all u) d) (s : price (.all u) ≤ K) :
    Pf Γ (rename (atSlot x) u) (d+2) :=
  (h.allE x).enlarge (max_le le_rfl s) le_rfl

theorem goodDepth (g : Fin n) : depth (good g) ≤ 430 := by
  have e := depth_rename (fun _ : Fin 1 => g) (good 0)
  rw [goodMap] at e
  exact e.le.trans (by decide +kernel)

theorem oneDepth (g a : Fin n) : depth (one g a) ≤ 430 := by
  have e := depth_rename (two g a) (one 0 1)
  rw [oneMap] at e
  exact e.le.trans (by decide +kernel)

theorem rowsDepth (g a z : Fin n) : depth (rows g a z) ≤ 430 := by
  have e := depth_rename (three g a z) (rows 0 1 2)
  rw [rowsMap] at e
  exact e.le.trans (by decide +kernel)

theorem ordDepth (y c t : Fin n) : depth (ordered y c t) ≤ 60 := by
  have e := depth_rename (three y c t) (ordered 0 1 2)
  rw [orderedEq] at e
  exact e.le.trans (by decide +kernel)

theorem entDepth (g a z : Fin n) : depth (entry g a z) ≤ 60 := by
  have e := depth_rename (three g a z) (entry 0 1 2)
  rw [entryEq] at e
  exact e.le.trans (by decide +kernel)

theorem room {r : HF.Formula n} (h : depth r ≤ 500) : price r ≤ K := by
  unfold price K; omega

theorem justify (h : Pf Γ (good g) 512) (r : Pf Γ (entry g a z) 512)
    (m : Pf Γ (.mem t z) 512) : Pf Γ (reason g a t) 550 := by
  rw [goodEq] at h
  change Pf Γ (.all (one g.succ 0)) 512 at h
  have b := specialise a h (room ((goodDepth g).trans (by decide)))
  rw [oneMap] at b
  change Pf Γ (one g a) 514 at b
  unfold one at b
  have c := specialise z b (room ((oneDepth g a).trans (by decide)))
  rw [rename,entryEq,rowsMap] at c
  change Pf Γ ((entry g a z).imp (rows g a z)) 516 at c
  have k : Pf Γ (firstRow g a z) 541 := (ap c r).left (room ((rowsDepth g a z).trans (by decide)))
  unfold firstRow at k
  have sm := rowsDepth g a z
  rw [rows,depth_and] at sm
  have ss : depth (firstRow g a z) ≤ 500 := by omega
  have t' := specialise t k (room ss)
  rw [rename,rename,reasonMap] at t'
  exact pad (ap t' m) (by decide)

theorem checkIntro (h : Pf Γ (good g) 512) (r : Pf Γ (entry g b y) 1000) :
    Pf Γ (checkAt y b) 1036 := by
  rw [checkEq]
  refine Deriv.exI g ?_ ?_
  case refine_2 => exact room ((checkDepth y b).trans (by decide))
  rw [Line.rename_and,goodMap,entryEq]
  have b1 := goodDepth g
  have b2 := entDepth g b y
  exact h.andI r (room (by rw [depth_and]; omega))

theorem childIntro (h : Pf Γ (good g) 512) (r : Pf Γ (entry g b y) 1000)
    (m : Pf Γ (.mem b a) 512) : Pf Γ (childAt y a) 1072 := by
  refine Deriv.exI b ?_ ?_
  case refine_2 => exact room ((childDepth y a).trans (by decide))
  rw [Line.rename_and,rename,renCheck]
  have b1 := checkDepth y b
  exact m.andI (checkIntro h r) (room (by rw [depth_and,depth]; omega))

theorem replace (h : Order.EqEnv Γ) (l : Pf Γ (ordered y c t) 512)
    (r : Pf Γ (ordered u x t) 512) (e : Pf Γ (entry g b u) 512) :
    Pf Γ (entry g b y) 1000 := by
  let D := ordered u x t :: ordered y c t :: Γ
  have H' : Order.EqEnv D := (h.push (ordered y c t)).push (ordered u x t)
  have a := (H'.injective (x:=u) (y:=x) (u:=y) (v:=c) (w:=t)
    List.mem_cons_self (.tail _ List.mem_cons_self)).1
  have eq : Pf Γ (.eq u y) 520 := by
    refine ((a.impI.impI.mp l).mp r).enlarge ?_ (by decide)
    have l1 := ordDepth u x t
    have l2 := ordDepth y c t
    simp only [price,depth,K]; omega
  have k : ∀ i, Pf Γ (.eq (three g b u i) (three g b y i)) 520 := by
    refine Fin.cases ?_ (Fin.cases ?_ (Fin.cases ?_ (fun i => i.elim0)))
    · exact pad (h.refl g) (by decide)
    · exact pad (h.refl b) (by decide)
    · exact eq
  have s := h.substitute (entry (0 : Fin 3) 1 2) (by decide +kernel)
    (three g b u) (three g b y) k
  rw [entryEq,entryEq] at s
  exact pad (ap s e) (by decide +kernel)
end Graph

end Q5Bounds.Frontend.SetProof.Decide
end
