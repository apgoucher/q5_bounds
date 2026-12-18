import Q5Bounds.Q5.Lower.Frontend.ForcingCheckLowBound
import Q5Bounds.Q5.Lower.Frontend.CodeUnion

/-! # One recursion graph for ranks, levels and check names -/
noncomputable section
namespace Q5Bounds.Frontend.SetProof.Hierarchy.Compute
open Q5Bounds.Q5.Lower
open LaverWA0 VonNeumannArithmetic
open CodeInduction
open GraphKit (depth depth_rename depth_and depth_ex computation)
open Force (Pf K pad get ap carry comp)
open SetArithmetic (rename two three)
open Order.Compose (Hit Goal done sub small iffF)
open Decide.Graph (orderedEq entryEq ordDepth entDepth entryMono carrySub entryIntro
  adjoin mapAdjoin atAdjoin subsetOfAdjoin changePair casesOr adjoinExists adjoinEntry)
open Atoms.Equation (join joinIntro Unions openOne forEach allIn)
open private Line.rename_and Line.rename_ex Line.rename_comp
  from Q5Bounds.Q5.Lower.Frontend.CodeLineTheory
variable {n m d e j : Nat} {Γ : List (HF.Formula n)} {Δ : List (HF.Formula m)}
    {f : Fin n → Fin m} {S C U B g h p x a b t y z v u : Fin n}
    {k : Operation}

def tag (k : Operation) (u t : Fin n) := rename (two t u) (relation k)
def contributes (k : Operation) (u z : Fin n) : HF.Formula n :=
  .all (.imp (tag k u.succ 0) (.mem 0 z.succ))
def provided (k : Operation) (h b z : Fin n) :=
  ex (andF (entry h.succ b.succ 0) (contributes k 0 z.succ))
def value (k : Operation) (g b t : Fin n) := ex (andF (entry g.succ b.succ 0) (tag k 0 t.succ))
def reason (k : Operation) (g a t : Fin n) := ex (andF (.mem 0 a.succ) (value k g.succ 0 t.succ))
def firstRow (k : Operation) (g a z : Fin n) : HF.Formula n :=
  .all (.imp (.mem 0 z.succ) (reason k g.succ a.succ 0))
def secondRow (k : Operation) (g a z : Fin n) : HF.Formula n :=
  .all (.imp (.mem 0 a.succ) (provided k g.succ 0 z.succ))
def rows (k : Operation) (g a z : Fin n) := andF (firstRow k g a z) (secondRow k g a z)
def good (k : Operation) (g : Fin n) : HF.Formula n :=
  .all (.all (.imp (entry g.succ.succ 1 0) (rows k g.succ.succ 1 0)))
def result (k : Operation) (x z : Fin n) :=
  ex (andF (good k 0) (entry 0 x.succ z.succ))
def available (k : Operation) (x : Fin n) := ex (result k x.succ 0)

theorem resultEq (k : Operation) (x z : Fin n) :
    result k x z = rename (two z x) (computation (relation k)) := by
  cases k <;> rfl

theorem tagMap (f : Fin n → Fin m) (u t : Fin n) :
    rename f (tag k u t) = tag k (f u) (f t) := by
  cases k <;> rfl

theorem contributesMap (f : Fin n → Fin m) (u z : Fin n) :
    rename f (contributes k u z) = contributes k (f u) (f z) := by
  cases k <;> rfl

theorem providedMap (f : Fin n → Fin m) (h b z : Fin n) :
    rename f (provided k h b z) = provided k (f h) (f b) (f z) := by
  cases k <;> rfl

theorem valueMap (f : Fin n → Fin m) (g b t : Fin n) :
    rename f (value k g b t) = value k (f g) (f b) (f t) := by
  cases k <;> rfl

theorem reasonMap (f : Fin n → Fin m) (g a t : Fin n) :
    rename f (reason k g a t) = reason k (f g) (f a) (f t) := by
  cases k <;> rfl

theorem rowsMap (f : Fin n → Fin m) (g a z : Fin n) :
    rename f (rows k g a z) = rows k (f g) (f a) (f z) := by
  cases k <;> rfl

theorem goodMap (f : Fin n → Fin m) (g : Fin n) :
    rename f (good k g) = good k (f g) := by
  cases k <;> rfl

theorem resultMap (f : Fin n → Fin m) (x z : Fin n) :
    rename f (result k x z) = result k (f x) (f z) := by
  cases k <;> rfl

theorem availableMap (f : Fin n → Fin m) (x : Fin n) :
    rename f (available k x) = available k (f x) := by
  cases k <;> rfl

theorem rowsDepth (k : Operation) (g a z : Fin n) : depth (rows k g a z) ≤ 44 := by
  have h := depth_rename (three g a z) (rows k 0 1 2)
  rw [rowsMap] at h
  exact h.le.trans (by cases k <;> decide +kernel)

theorem reasonDepth (k : Operation) (g a t : Fin n) : depth (reason k g a t) ≤ 37 := by
  have h := depth_rename (three g a t) (reason k 0 1 2)
  rw [reasonMap] at h
  exact h.le.trans (by cases k <;> decide +kernel)

theorem goodDepth (k : Operation) (g : Fin n) : depth (good k g) ≤ 44 := by
  have h := depth_rename (fun _ : Fin 1 => g) (good k 0)
  rw [goodMap] at h
  exact h.le.trans (by cases k <;> decide +kernel)

theorem availableDepth (k : Operation) (x : Fin n) : depth (available k x) ≤ 52 := by
  have h := depth_rename (fun _ : Fin 1 => x) (available k 0)
  rw [availableMap] at h
  exact h.le.trans (by cases k <;> decide +kernel)

theorem contributesDepth (k : Operation) (u z : Fin n) : depth (contributes k u z) ≤ 32 := by
  have h := depth_rename (two u z) (contributes k 0 1)
  rw [contributesMap] at h
  exact h.le.trans (by cases k <;> decide +kernel)

end Q5Bounds.Frontend.SetProof.Hierarchy.Compute
end
