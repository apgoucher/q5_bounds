import Q5Bounds.Q5.Lower.Frontend.CodeJointFilterSpec
import Q5Bounds.Q5.Lower.Frontend.CodeDecoderExchangeSetup
import Q5Bounds.Q5.Lower.Frontend.CodeRowExchangePoint

/-! # Supplying the eleven bounded ground filters

The predicates cover joint adjunction, the eight common row separation
tests and the two interchange tests. The resulting deductions choose
bounded sets of rows. Their use as names depends separately on liveness
and the existence of suitable low tags. -/
noncomputable section
namespace Q5Bounds.Frontend.SetProof.Search.Reflection.Operation.Forward.Joint.Filter
open Q5Bounds.Q5.Lower
open LaverWA0 VonNeumannArithmetic
open CodeInduction
open SetArithmetic (rename two three)
open GraphKit (depth depth_and depth_rename depth_ex)
open Force
open Atoms.EqLogic (active activeDepth)
open private Line.rename_and Line.rename_ex Line.rename_comp from Q5Bounds.Q5.Lower.Frontend.CodeLineTheory
variable {n m d : Nat} {Γ : List (HF.Formula n)} {Δ : List (HF.Formula m)}
    {w : Site n} {A j r z t h L : Fin n} {ρ : Fin 4 → Fin n} {P : HF.Formula 5}
    {Ω : List (HF.Formula 1)}
attribute [local irreducible] Force.tr Atoms.EqLogic.active

open DecoderArithmetic

theorem atSetup (s : depth P ≤ 9000) :
    Source.Deduction ForcedFinish.start
      (Line.read (PathSeparate.sepF (body P)) Fin.elim0) (2^20) 500000 :=
  PathSeparate.deepSetup _ (by decide) ((bodyDepth s).trans (by decide))

def lift (P : HF.Formula 2) : HF.Formula 5 := Values.test P 1 0

def rowTests : List (HF.Formula 5) :=
  [lift (Unpair.LeftProof.point 1 0), Iteration.P, lift (Row.Recognize.compareAt 1 0),
   lift (Values.pred symbols.add), lift (Values.pred symbols.mul),
   lift (Unpair.before 1 0), lift (Unpair.after 1 0), Unpair.predicate]

def tests : List (HF.Formula 5) :=
  Patch.P :: lift (Unpair.LeftProof.addPoint 1 0) :: lift (Unpair.Interchange.point 1 0) :: rowTests

theorem rowShape : rowTests.map RawSeparate.sepF = Row.Input.separations := rfl

theorem bounds {P : HF.Formula 5} (k : P ∈ tests) : depth P ≤ 9000 := by
  simp only [tests,rowTests,List.mem_cons,List.not_mem_nil,or_false] at k
  rcases k with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  all_goals try rw [lift,Values.test,depth_rename]
  all_goals decide +kernel

def law (P : HF.Formula 5) := PathSeparate.sepF (body P)

def augment (Ω : List (HF.Formula 1)) :=
  tests.map (fun P => closedAtInput (law P)) ++ Ω

theorem background (b : Background Ω) : Background (augment Ω) := by
  intro u i
  rcases List.mem_append.mp i with h | h
  · obtain ⟨P,k,rfl⟩ := List.mem_map.mp h
    exact b.consClosed (atSetup (bounds k)) (by decide) (by decide) _ List.mem_cons_self
  · exact b u h

theorem retain (i : closedAtInput (law P) ∈ Ω) :
    Order.closed 12 (law P) ∈ site (prepared Ω) :=
  extraAt (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ i)))))

theorem available (Ω : List (HF.Formula 1)) (k : P ∈ tests) :
    Order.closed 12 (law P) ∈ site (prepared (augment Ω)) :=
  retain (List.mem_append_left _ (List.mem_map_of_mem (f:=fun P => closedAtInput (law P)) k))

theorem use {f : Fin 12 → Fin n} (k : P ∈ tests)
    (i : Force.extend f (site (prepared (augment Ω))) Γ) (L A : Fin n) (ρ : Fin 4 → Fin n) :
    Pf Γ (choose P (progressSite.map f) L A ρ) 18 :=
  separate (bounds k) (Values.closedMap i (available Ω k)) _ L A ρ

theorem patch {f : Fin 12 → Fin n}
    (i : Force.extend f (site (prepared (augment Ω))) Γ) (L A p g v : Fin n) :
    Pf Γ (choose Patch.P (progressSite.map f) L A (Fin.cases p (three g v v))) 18 :=
  use List.mem_cons_self i L A _

end Q5Bounds.Frontend.SetProof.Search.Reflection.Operation.Forward.Joint.Filter
end
