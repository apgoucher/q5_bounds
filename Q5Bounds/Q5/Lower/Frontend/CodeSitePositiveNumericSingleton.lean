import Q5Bounds.Q5.Lower.Frontend.CodeSitePositiveNumericDecode
import Q5Bounds.Q5.Lower.Frontend.CodeRowUnaryLookupInsert
import Q5Bounds.Q5.Lower.Frontend.CodeRowShiftExtend
import Q5Bounds.Q5.Lower.Frontend.CodeRowTrailRoom

/-! # A one-row internal answer is bounded

Adjunction to the empty set gives a singleton. Every member is equal to
the given address, so the successor of that address bounds the entire set.
-/

noncomputable section
namespace Q5Bounds.Frontend.SetProof.Prepared.Comparison.Root
open Q5Bounds.Q5.Lower
open Q5Bounds.Choice.SetForcing.Certificate (tripleF)
open LaverWA0 VonNeumannArithmetic
open CodeInduction
open SetArithmetic (rename)
open GraphKit (depth depth_rename depth_and depth_ex)
open Source.Forcing.Arithmetic.Test (pairF numeralF tagged)
open Strong (Pf K fit pad carry ap get extra)
open Row.MP.Witness.Reach (Base)
open Row.Rejection.Trail (Fits done)
open Row.Rejection.Probe.Logic.Special.Alignment (index indexMap indexSize Address)
open Row.Rejection.Term (tripleMap)
open private Line.rename_number Line.rename_comp Line.rename_and Line.rename_pair
  Line.rename_ex Line.rename_plus Line.rename_num
  from Q5Bounds.Q5.Lower.Frontend.CodeLineTheory
variable {n m d e k : Nat} {Γ : List (HF.Formula n)} {Δ : List (HF.Formula m)}
  {g : Fin n → Fin m} {good : HF.Formula 1}
  {T σ N r a b i j u x y z p h w o : Fin n}

open Search.Reflection.Operation.Forward.Joint (adjoinF insertAt)
open Row.Unary.Lookup (insertMap)
open Row.Rejection.Trail (nextNumber)
variable {W l : Fin n}

/-- A singleton with its actual empty-set witness. -/
def SingleRow (Γ : List (HF.Formula n)) (W i : Fin n) : Prop :=
  ∃ z, Pf Γ (empty z) 0 ∧ Pf Γ (insertAt z i W) 0

theorem SingleRow.map (h : SingleRow Γ W i) (e : Force.extend g Γ Δ) :
    SingleRow Δ (g W) (g i) := by
  obtain ⟨z,zero,ins⟩ := h
  have s := carry e ins
  rw [insertMap] at s
  exact ⟨g z,carry e zero,s⟩

theorem SingleRow.only (h : SingleRow Γ W i) (x : Pf Γ (.mem j W) d) :
    Pf Γ (.eq j i) (d+36) := by
  obtain ⟨z,zero,ins⟩ := h
  have v := ap ((Row.Unary.Lookup.member ins j).left (of_decide_eq_true rfl)) x
  have denied : Pf Γ ((HF.Formula.mem j z).imp .bot) 2 :=
    (zero.allE j).enlarge (of_decide_eq_true rfl) le_rfl
  exact pad (ap v denied) (by omega)

theorem SingleRow.enter (h : SingleRow Γ W i) (A : Base Γ) :
    Pf Γ (.mem i W) 27 := by
  obtain ⟨z,_,ins⟩ := h
  have r : Pf Γ (orF (.mem i z) (.eq i i)) 4 :=
    Fits.right _ (done (Order.AtRank.refl (by decide) A.eq i)) (of_decide_eq_true rfl)
  exact ap ((Row.Unary.Lookup.member ins i).right (of_decide_eq_true rfl)) r

theorem SingleRow.bound (h : SingleRow Γ W i) (s : AddSeed.Pf Γ (successor i l) 0) :
    Pf Γ (contains W l) 291 := by
  let e := Force.comp (Strong.bind Γ (number 0))
    (Force.addContext _ (HF.Formula.mem 0 W.succ))
  have v := (h.map e).only (j:=0) (d:=0) (get List.mem_cons_self)
  have edge : Pf _ (orF (.mem 0 i.succ) (.eq 0 i.succ)) 38 :=
    Fits.right _ (done v) (of_decide_eq_true rfl)
  have lt := (AddAdvance.successorTest
    (AddSeed.pad (DecoderArithmetic.Values.succMap e s) (by decide)) 0).2
  exact (done (ap (lt.enlarge (show AddSeed.K ≤ K by decide) le_rfl) edge)).imp.imp.all
    (of_decide_eq_true rfl)

theorem SingleRow.bounded (h : SingleRow Γ W i) (A : Base Γ)
    (ni : AddSeed.Pf Γ (number i) 0) : Pf Γ (finite W) 1327 := by
  refine nextNumber (d:=327) A ni (of_decide_eq_true rfl) ?_
  intro m Δ f e j nj step
  have z : Fits Δ (finite (f W)) 327 := by
    apply Fits.some j
    rw [Line.rename_and,Line.rename_number,renameContains]
    exact (done (nj.enlarge (show AddSeed.K ≤ K by decide) le_rfl)).and (done ((h.map e).bound step))
  exact z (of_decide_eq_true rfl)

theorem SingleRow.answer (h : SingleRow Γ W i) (A : Base Γ)
    (sg : depth good ≤ 1000) (ni : AddSeed.Pf Γ (number i) 0)
    (ok : Pf Γ (accepts good W) d) :
    Pf Γ (can good i) (max 1327 d+60) := by
  refine Fits.some (d:=max 1327 d+48) W ?_ ((canSize sg i).trans (by decide))
  rw [Line.rename_and,rename,Line.rename_and,renameAccepts]
  refine Fits.pad ((done (h.enter A)).and ((done (h.bounded A ni)).and (done ok))) (by omega)

end Q5Bounds.Frontend.SetProof.Prepared.Comparison.Root
end
