import Q5Bounds.Q5.Lower.Frontend.CodeSiteBoundedSelector
import Q5Bounds.Q5.Lower.Frontend.CodeSiteRankUnionDecode

/-! # The selector's row at a fixed head

Unpack the three outer witnesses of the ground selector predicate.
The row test retains the index and the candidate member as quantifiers.
-/
noncomputable section
namespace Q5Bounds.Frontend.SetProof.Search.Reflection.Operation.Forward.Joint.Lookup.Listing
open Q5Bounds.Q5.Lower
open LaverWA0 VonNeumannArithmetic
open CodeInduction
open SetArithmetic (rename two)
open GraphKit (depth depth_and depth_ex depth_rename)
open Order.Compose (Hit Goal done level)
open Force (Pf K T Site named get ap pad carry comp)
open Decide
open Decide.CheckSeparation (describe takeTest useFilter carryDescription)
open private Line.rename_and Line.rename_ex Line.rename_comp
  from Q5Bounds.Q5.Lower.Frontend.CodeLineTheory
variable {n m d h : Nat} {Γ : List (HF.Formula n)} {Δ : List (HF.Formula m)}
  {w : Site n} {f : Fin n → Fin m} {Ω : List (HF.Formula 1)}
  {W κ L b M U x y c p : Fin n} {q : HF.Formula n}

open Prepared.Tag
open Prepared.Bearing.HeadSite (expanded)
open Measure.Pinned (targetSite)
open Force (Bundle tr)
open private Line.downF Line.powersF Line.commonF Line.omegaF
  from Q5Bounds.Q5.Lower.Frontend.CodeRegion

open Force (valid edge carryValid carryEdge N)
open Atoms.EqLogic (eqAt memAt carryEq)
open SetArithmetic (three)
variable {s r t z u v a b j : Fin n} {α : Fin 19 → Fin n}

open Foundation (carryMem)
open Atoms.EqLogic (carryActive)
open Force (carryTr)

namespace Transversal
variable {A B C X Y Z : Fin n}

open Source.Forcing.Realize.Selector (selectorF selectorDepth hitF possibleF)
open Q5Bounds.Choice.SetForcing (atomic)
open Q5Bounds.Choice.SetForcing.Atomic (five)
open private Union.single from Q5Bounds.Q5.Lower.Frontend.CodeSiteRankUnionFilterRead
variable {σ : Fin 5 → Fin n} {J R H S : Fin n} {Q : HF.Formula n}

/-- The selected head and output occupy slots 0 and 1. Their
parameters are the family, scope, index bound and local order. -/
def criteria : HF.Formula 7 :=
  andF (.mem 0 5) <| andF (.mem 1 3) <| ex <| ex <|
  andF (.mem 1 6) <| andF (.mem 0 5) <|
  andF (rename (five 2 0 4 7 8) atomic.member) <|
  andF (hitF 7 8 6 2 1 3 0)
    (.all (.imp (.mem 0 2) (.imp (possibleF 8 9 7 6 3 1 0) .bot)))

def row (σ : Fin 5 → Fin n) (x t : Fin n) :=
  rename (Fin.cases t (Fin.cases x σ)) criteria

def parts (σ : Fin 5 → Fin n) (r c x t : Fin n) :=
  andF (VonNeumannArithmetic.ordered x c r) (andF (doubleton t t c) (row σ x t))

theorem rowMap (f : Fin n → Fin m) :
    rename f (row σ x t) = row (f ∘ σ) (f x) (f t) := by
  rw [row,Line.rename_comp,row]
  exact congrArg (fun g => rename g criteria)
    (funext (Fin.cases rfl (Fin.cases rfl fun _ => rfl)))

theorem partsMap (f : Fin n → Fin m) :
    rename f (parts σ r c x t) = parts (f ∘ σ) (f r) (f c) (f x) (f t) := by
  simp only [parts,Line.rename_and,rowMap]
  rfl

open Q5Bounds.Choice.SetForcing.Atomic (mapFive)

theorem hitMap {i j : Fin n} (f : Fin n → Fin m) :
    rename f (hitF C R S t i j X) = hitF (f C) (f R) (f S) (f t) (f i) (f j) (f X) := by
  simp only [hitF,Line.rename_and,Line.rename_ex,Line.rename_comp,mapFive]
  rfl

theorem possibleMap {i j : Fin n} (f : Fin n → Fin m) :
    rename f (possibleF C R S t i j X) =
      possibleF (f C) (f R) (f S) (f t) (f i) (f j) (f X) := by
  simp only [possibleF,Line.rename_and,Line.rename_ex,hitMap]
  rfl

theorem selectorShape : selectorF =
    ex (ex (ex (parts (fun i => i.succ.succ.succ.succ) 3 2 1 0))) := by
  simp only [selectorF,parts,row,criteria,Line.rename_and,Line.rename_ex,Line.rename_comp,
    mapFive,hitMap,possibleMap,rename]
  rfl

theorem openRow
    (h : Hit Γ (selection.atRow σ r) 51)
    (sm : depth Q ≤ 430)
    (go : ∀ {m} {Δ : List (HF.Formula m)} {f : Fin n → Fin m}, Force.extend f Γ Δ →
      ∀ c x t, Pf Δ (VonNeumannArithmetic.ordered x c (f r)) 24 →
        Pf Δ (doubleton t t c) 48 → Hit Δ (row (f ∘ σ) x t) 48 →
        Pf Δ (rename f Q) d) : Pf Γ Q (d+240) := by
  unfold BoundedName.Test.atRow at h
  simp only [selection,selectorShape,Line.rename_ex,partsMap] at h
  refine pad (Union.single (d:=d+160) h (Order.room sm) ?_) (by omega)
  intro Δ i b s₁
  refine pad (Union.single (d:=d+100) b s₁ ?_) (by omega)
  intro Θ j c s₂
  refine pad (Union.single (d:=d) c s₂ ?_) (by omega)
  intro Ξ k u _
  simp only [Line.rename_comp]
  unfold parts at u
  exact go (comp (comp i j) k) 2 1 0 u.left.pf u.right.left.pf u.right.right

theorem rowFacts (a : Hit Γ (row σ x t) 48) :
    Pf Γ (.mem t (σ 3)) 72 ∧ Pf Γ (.mem x (σ 1)) 96 := by
  unfold row criteria at a
  rw [Line.rename_and,Line.rename_and] at a
  exact ⟨a.left.pf,a.right.left.pf⟩

end Transversal

end Q5Bounds.Frontend.SetProof.Search.Reflection.Operation.Forward.Joint.Lookup.Listing
end
