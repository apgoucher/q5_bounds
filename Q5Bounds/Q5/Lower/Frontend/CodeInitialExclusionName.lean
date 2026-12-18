import Q5Bounds.Q5.Lower.Frontend.CodeInitialExclusionPick
import Q5Bounds.Choice.LongPaths

/-! # The bounded name for the path

At index i accept b when a path through the earlier indices admits
b as its next least-listed move. Use the same formula at every length.
The forced pair test in the filter allows any equivalent pair name.
The bounding set provides one concrete pair name for every required row.
-/
noncomputable section
namespace Q5Bounds.Frontend.SetProof.GraphCollect.Assemble.Gap.Early.Index.DC.Exclusion.PathName
open Q5Bounds.Q5 Q5Bounds.Q5.Lower
open LaverWA0 VonNeumannArithmetic
open CodeInduction CodeInduction.ForcedFinish
open SetArithmetic (rename three)
open Force (Site Pf edge checkAt)
open GraphKit (depth depth_and depth_ex depth_rename)
open DC.First
open HeadForcing.Dependent.Transition (pairAt)
open Search.Reflection.Operation.Forward.Joint.Lookup.Listing.BoundedName (Test Table)
open Source.Forcing.Realize.Critical (forceDepth)
open Hierarchy.FirstHead (renameAtomic)
open Q5Bounds.Choice.SetForcing
open private Line.rename_and Line.rename_ex Line.rename_comp
  from Q5Bounds.Q5.Lower.Frontend.CodeLineTheory

variable {n m d : Nat} {Γ : List (HF.Formula n)}
  {w : Site n} {p q i a b z r c η Y B F S : Fin n}
local notation "op" => VonNeumannArithmetic.ordered

def fields (w : Site n) (η q Y B F S r z c p a i b : Fin n) :=
  andF (nextAt w p i b Y B F S)
    (andF (pairAt w p i b z)
      (andF (op z c r) (andF (doubleton p p c)
        (andF (Force.valid w p) (andF (edge w p q) (andF (.mem a η) (checkAt i a)))))))

theorem fieldsMap (f : Fin n → Fin m) :
    rename f (fields w η q Y B F S r z c p a i b) =
      fields (w.map f) (f η) (f q) (f Y) (f B) (f F) (f S) (f r) (f z) (f c)
        (f p) (f a) (f i) (f b) := by
  simp only [fields,Line.rename_and,nextMap,pairAt,tr,renameAtomic,SetArithmetic.three_map,
    Decide.renCheck]
  rfl

def clause (w : Site n) (η q Y B F S r : Fin n) :=
  let j : Fin n → Fin (n+6) := Fin.succ ∘ Fin.succ ∘ Fin.succ ∘ Fin.succ ∘ Fin.succ ∘ Fin.succ
  ex (ex (ex (ex (ex (ex (fields (w.map j) (j η) (j q) (j Y) (j B) (j F) (j S)
    (j r) 5 4 3 2 1 0))))))

theorem clauseMap (f : Fin n → Fin m) :
    rename f (clause w η q Y B F S r) =
      clause (w.map f) (f η) (f q) (f Y) (f B) (f F) (f S) (f r) := by
  simp only [clause,Line.rename_ex,fieldsMap]
  rfl

/-- Putting the most complex conjunct first keeps the entire filter
within the existing bound for privileged Separation tests. -/
def filter := clause (n:=9) ⟨1,2,1⟩ 3 4 5 6 7 8 0

private theorem fieldsSize (w : Site n) (η q Y B F S r z c p a i b : Fin n) :
    depth (fields w η q Y B F S r z c p a i b) ≤ 392 := by
  have go : depth (nextAt w p i b Y B F S) ≤ 390 :=
    (forceDepth nextF p w.carrier w.order (slots i b Y B F S)).trans
      (Nat.add_le_add_left (Nat.mul_le_mul_left 4 nextDepth) 86)
  have pr : depth (pairAt w p i b z) ≤ 162 :=
    (forceDepth (op 0 1 2) p w.carrier w.order (three i b z)).trans (by decide +kernel)
  have ch := Decide.CheckSeparation.checkHeight i a
  have sm : depth (andF (op z c r) (andF (doubleton p p c)
      (andF (Force.valid w p) (andF (edge w p q) (andF (.mem a η) (checkAt i a)))))) ≤ 100 :=
    by
      have h₁ : depth (op z c r) ≤ 19 := of_decide_eq_true rfl
      have h₂ : depth (doubleton p p c) ≤ 19 := of_decide_eq_true rfl
      have h₃ : depth (edge w p q) ≤ 24 := of_decide_eq_true rfl
      have h₄ : depth (Force.valid w p) = 0 := rfl
      have h₅ : depth (HF.Formula.mem a η) = 0 := rfl
      simp only [depth_and,h₅,h₄]; omega
  rw [fields,depth_and,depth_and]
  omega

private theorem packSize (P : HF.Formula 15) (sm : depth P ≤ 392) :
    depth (ex (ex (ex (ex (ex (ex P)))))) ≤ 410 := by
  simp only [depth_ex]
  omega

theorem filterSize : depth filter ≤ 410 := by
  unfold filter clause
  apply packSize
  exact fieldsSize ..

def test : Test 8 := ⟨filter, by decide, filterSize.trans (by decide)⟩

def params (w : Site n) (η q Y B F S : Fin n) : Fin 8 → Fin n :=
  Fin.cases w.carrier (Fin.cases w.order (Fin.cases η (Fin.cases q
    (Fin.cases Y (three B F S)))))

theorem paramsMap (f : Fin n → Fin m) :
    f ∘ params w η q Y B F S = params (w.map f) (f η) (f q) (f Y) (f B) (f F) (f S) :=
  funext (Fin.cases rfl (Fin.cases rfl (Fin.cases rfl (Fin.cases rfl
    (Fin.cases rfl (Fin.cases rfl (Fin.cases rfl (Fin.cases rfl (fun x => x.elim0)))))))))

theorem evalRow (w : Site n) (η q Y B F S r : Fin n) :
    test.atRow (params w η q Y B F S) r = clause w η q Y B F S r := by
  change rename _ (clause (n:=9) ⟨1,2,1⟩ 3 4 5 6 7 8 0) = _
  rw [clauseMap]
  rfl

abbrev Name (Γ : List (HF.Formula n)) (w : Site n) (η q Y B F S H T : Fin n) :=
  Table Γ test (params w η q Y B F S) H T

theorem carryName {H T : Fin n} {Δ : List (HF.Formula m)} {f : Fin n → Fin m}
    (h : Name Γ w η q Y B F S H T) (l : Force.extend f Γ Δ) :
    Name Δ (w.map f) (f η) (f q) (f Y) (f B) (f F) (f S) (f H) (f T) := by
  unfold Name
  rw [← paramsMap]
  exact h.map l

end Q5Bounds.Frontend.SetProof.GraphCollect.Assemble.Gap.Early.Index.DC.Exclusion.PathName
end
