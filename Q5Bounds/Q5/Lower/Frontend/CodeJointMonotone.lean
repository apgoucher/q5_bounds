import Q5Bounds.Q5.Lower.Frontend.CodeJointMonotoneExtra
import Q5Bounds.Q5.Lower.Frontend.CodeDecoderMonotoneSetup
import Q5Bounds.Q5.Lower.Frontend.CodeJointSymmetryOrder

/-! # A joint site supporting the twenty-first arithmetic law -/
noncomputable section
namespace Q5Bounds.Frontend.SetProof.Search.Reflection.Operation.Forward.Joint.Mono
open Q5Bounds.Q5.Lower
open LaverWA0 VonNeumannArithmetic
open CodeInduction
open Force DecoderArithmetic
open GraphKit (depth depth_rename depth_and depth_ex)
open SetArithmetic (rename)
variable {Ω : List (HF.Formula 1)}

abbrev test := Filter.lift (Monotone.point 1 0)
def augment (Ω : List (HF.Formula 1)) := closedAtInput (Filter.law test) :: Ω
abbrev laws := Monotone.separation :: Row.Rejection.arithmeticLaws
abbrev rowTheory := Order.closed 5 Monotone.separation :: Commutative.rowTheory 5

theorem includeOld : ∀ p ∈ Commutative.rowTheory 5, p ∈ rowTheory :=
  fun _ h => .tail _ h

theorem lawAt : ∀ p ∈ laws, Order.closed 5 p ∈ rowTheory := by
  intro p h
  change Order.closed 5 p ∈ laws.map (Order.closed 5)
  exact List.mem_map_of_mem h

theorem background (h : Background Ω) : Background (augment Ω) :=
  h.consClosed (Filter.atSetup (Monotone.small.trans (by decide))) (by decide) (by decide)

theorem input (h : Background Ω) :
    Background (base (full (Joint.augment (augment Ω)))) :=
  Joint.input (background h)

theorem imageInput (h : Background Ω) :
    Background (base (full (Joint.augment (Symmetry.Image.context (augment Ω))))) :=
  Joint.input (Symmetry.Image.insert (background h))

theorem assembleAt (h : closedAtInput (Filter.law test) ∈ Ω)
    (i : Nonempty (SitePlan (Joint.theoryAt Ω)))
    (o : Orders (Joint.augment Ω)) (r : Row.Input.Remaining rowTheory) :
    SetupProofs (withCollection (base (full (Joint.augment Ω)))) rowTheory := by
  refine Extra.assemble (ps:=[test]) ?_ ?_ i o r
  · intro p hp
    obtain rfl := List.mem_singleton.mp hp
    exact Monotone.small
  intro p hp
  obtain rfl := List.mem_singleton.mp hp
  exact h

theorem assembleRow (i : Nonempty (SitePlan (Joint.theoryAt (augment Ω))))
    (o : Orders (Joint.augment (augment Ω))) (r : Row.Input.Remaining rowTheory) :
    SetupProofs (withCollection (base (full (Joint.augment (augment Ω))))) rowTheory :=
  assembleAt List.mem_cons_self i o r

theorem assembleImageRow (i : Nonempty (SitePlan (Joint.theoryAt (Symmetry.Image.context (augment Ω)))))
    (o : Orders (Joint.augment (Symmetry.Image.context (augment Ω))))
    (r : Row.Input.Remaining rowTheory) :
    SetupProofs (withCollection (base (full (Joint.augment (Symmetry.Image.context (augment Ω))))))
      rowTheory :=
  assembleAt (.tail _ List.mem_cons_self) i o r

open Row
variable {n : Nat} {Γ Δ : List (HF.Formula n)}

private theorem consIncl {α : Type} {A B : List α} (p : α)
    (i : ∀ u ∈ A, u ∈ B) : ∀ u ∈ p :: A, u ∈ p :: B := by
  intro q h
  rcases List.mem_cons.mp h with rfl | h
  · exact List.mem_cons_self
  exact .tail _ (i _ h)

private theorem mapIncl {α β : Type} {A B : List α} (f : α → β)
    (i : ∀ u ∈ A, u ∈ B) : ∀ u ∈ A.map f, u ∈ B.map f := by
  intro q h
  obtain ⟨u,j,rfl⟩ := List.mem_map.mp h
  exact List.mem_map_of_mem (i _ j)

private theorem appendIncl {α : Type} {A B : List α} (L : List α)
    (i : ∀ u ∈ A, u ∈ B) : ∀ u ∈ L ++ A, u ∈ L ++ B := by
  intro q h
  rcases List.mem_append.mp h with h | h
  · exact List.mem_append_left _ h
  exact List.mem_append_right _ (i _ h)

private theorem insideIncl (i : ∀ u ∈ Γ, u ∈ Δ) (k : Nat) (p : HF.Formula (n+k)) :
    ∀ u ∈ Recognize.inside Γ k p, u ∈ Recognize.inside Δ k p := by
  induction k with
  | zero => exact consIncl p i
  | succ k ih =>
    rw [Recognize.inside,Recognize.inside]
    exact consIncl _ (mapIncl _ (ih (ex p)))

theorem whereIncl {A B : List (HF.Formula 5)} (i : ∀ u ∈ A, u ∈ B) :
    ∀ u ∈ Recognize.whereAt A, u ∈ Recognize.whereAt B := by
  have ctx : ∀ u ∈ Row.context A, u ∈ Row.context B :=
    appendIncl _ (mapIncl _ i)
  have outer : ∀ u ∈ Row.other A, u ∈ Row.other B := consIncl _ ctx
  have inner : ∀ u ∈ Row.opened A, u ∈ Row.opened B :=
    consIncl _ (mapIncl _ (consIncl _ (mapIncl _ outer)))
  exact insideIncl inner 7 Recognize.fields

theorem remainingIncl {A B : List (HF.Formula 5)} (i : ∀ u ∈ A, u ∈ B)
    (h : Row.Input.Remaining A) : Row.Input.Remaining B := by
  have w := whereIncl i
  exact ⟨h.reject.weaken w,h.mp.weaken (consIncl _ w),h.generalize.weaken (consIncl _ w),
    h.weaken.weaken (consIncl _ w),h.substitute.weaken (consIncl _ w),
    fun j u => (h.prop j u).weaken (consIncl _ w),
    fun j u => (h.quant j u).weaken (consIncl _ w)⟩

theorem reportIncl {A B : List (HF.Formula 0)} (i : ∀ u ∈ A, u ∈ B)
    (h : Rejection.TagReport A) : Rejection.TagReport B :=
  Deriv.weaken h (appendIncl _ (consIncl _ (mapIncl _ i)))

theorem liftReport (h : Row.Rejection.TagReport Row.Rejection.arithmeticLaws) :
    Row.Rejection.TagReport laws :=
  reportIncl (fun _ i => .tail _ i) h

theorem liftRemaining (h : Row.Input.Remaining (Commutative.rowTheory 5)) :
    Row.Input.Remaining rowTheory :=
  remainingIncl includeOld h

end Q5Bounds.Frontend.SetProof.Search.Reflection.Operation.Forward.Joint.Mono
end
