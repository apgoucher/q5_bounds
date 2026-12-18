import Q5Bounds.Q5.Lower.Frontend.CodeHeadHistory

/-! # Rows of the history relation in the unrestricted forcing order -/
noncomputable section
namespace Q5Bounds.Frontend.SetProof.HeadForcing
open Q5Bounds.Q5.Lower
open LaverWA0 VonNeumannArithmetic
open CodeInduction CodeInduction.ForcedFinish
open SetArithmetic (rename three)
open GraphKit (depth depth_and depth_ex depth_rename)
open Force (Pf K Site get pad ap carry comp edge carryEdge carryValid)
open Order.Compose (Hit Goal done)
open private Line.rename_and Line.rename_ex Line.rename_comp
  from Q5Bounds.Q5.Lower.Frontend.CodeLineTheory
open GraphCollect.Assemble.Gap.Early.Index.DC.First
open Search.Reflection.Operation.Forward.Joint
open Search.Reflection.Operation.Forward.Joint.Lookup.Listing
open BoundedName (Table)
open Hierarchy.FirstHead (renameAtomic)
namespace Dependent.Transition
variable {n m d e : Nat} {Γ : List (HF.Formula n)} {Δ : List (HF.Formula m)}
  {w : Site n} {f : Fin n → Fin m} {κ X U B T t R H p q b c r a y : Fin n}
  {Q : HF.Formula n}
local notation "op" => VonNeumannArithmetic.ordered

/-- Slots in the translation of the transition clause. -/
def arguments (a y b κ X U B T t : Fin n) : Fin 9 → Fin n :=
  Fin.cases a (Fin.cases y (Fin.cases b (Fin.cases κ (Fin.cases X
    (Fin.cases U (three B T t))))))

def forces (w : Site n) (p a y b κ X U B T t : Fin n) : HF.Formula n :=
  tr p w.carrier w.order (arguments a y b κ X U B T t) accepts

theorem paramsMap (f : Fin n → Fin m) :
    f ∘ params w κ X U B T t = params (w.map f) (f κ) (f X) (f U) (f B) (f T) (f t) :=
  funext (Fin.cases rfl (Fin.cases rfl (Fin.cases rfl (Fin.cases rfl
    (Fin.cases rfl (Fin.cases rfl (Fin.cases rfl (Fin.cases rfl (fun i => i.elim0)))))))))

theorem forcesMap (f : Fin n → Fin m) :
    rename f (forces w p a y b κ X U B T t) =
      forces (w.map f) (f p) (f a) (f y) (f b) (f κ) (f X) (f U) (f B) (f T) (f t) := by
  have h : f ∘ arguments a y b κ X U B T t =
      arguments (f a) (f y) (f b) (f κ) (f X) (f U) (f B) (f T) (f t) :=
    funext (Fin.cases rfl (Fin.cases rfl (Fin.cases rfl (Fin.cases rfl (Fin.cases rfl
      (Fin.cases rfl (Fin.cases rfl (Fin.cases rfl (Fin.cases rfl (fun i => i.elim0))))))))))
  unfold forces tr
  rw [renameAtomic,h]
  rfl

theorem forcesSize (w : Site n) (p a y b κ X U B T t : Fin n) :
    depth (forces w p a y b κ X U B T t) ≤ 330 := by
  have z := Source.Forcing.Realize.Critical.forceDepth accepts p w.carrier w.order
    (arguments a y b κ X U B T t)
  rw [acceptSize] at z
  exact z

private def fields (w : Site n) (κ X U B T t r b c p a y : Fin n) :=
  andF (op b c r) (andF (doubleton p p c)
    (andF (Force.valid w p) (forces w p a y b κ X U B T t)))

private theorem fieldsMap (f : Fin n → Fin m) :
    rename f (fields w κ X U B T t r b c p a y) =
      fields (w.map f) (f κ) (f X) (f U) (f B) (f T) (f t) (f r) (f b) (f c) (f p)
        (f a) (f y) := by
  simp only [fields,Line.rename_and,forcesMap]
  rfl

private def clause (w : Site n) (κ X U B T t r : Fin n) :=
  let j : Fin n → Fin (n+5) := Fin.succ ∘ Fin.succ ∘ Fin.succ ∘ Fin.succ ∘ Fin.succ
  ex (ex (ex (ex (ex (fields (w.map j) (j κ) (j X) (j U) (j B) (j T) (j t)
    (j r) 4 3 2 1 0)))))

private theorem clauseMap (f : Fin n → Fin m) :
    rename f (clause w κ X U B T t r) =
      clause (w.map f) (f κ) (f X) (f U) (f B) (f T) (f t) (f r) := by
  simp only [clause,Line.rename_ex,fieldsMap]
  rfl

private theorem evalRow (w : Site n) (κ X U B T t r : Fin n) :
    test.atRow (params w κ X U B T t) r = clause w κ X U B T t r := by
  change rename _ (clause (n:=9) ⟨1,2,1⟩ 3 4 5 6 7 8 0) = _
  rw [clauseMap]
  rfl

theorem put (h : Table Γ test (params w κ X U B T t) H R) (l : Pf Γ (.mem r H) d)
    (o : Pf Γ (op b c r) d) (tag : Pf Γ (doubleton p p c) d)
    (v : Pf Γ (Force.valid w p) d) (law : Pf Γ (forces w p a y b κ X U B T t) d) :
    Pf Γ (.mem r R) (d+160) := by
  have z : Goal Γ (fields w κ X U B T t r b c p a y) (d+72) := by
    unfold fields
    exact ((done o).leftRight ((done tag).leftRight
      ((done v).leftRight (done law)))).raise (by omega)
  have j : Goal Γ (clause w κ X U B T t r) (d+132) := by
    unfold clause
    refine Goal.witness (d:=d+120) b ?_
    simp only [Line.rename_ex,fieldsMap]
    refine Goal.witness (d:=d+108) c ?_
    simp only [Line.rename_ex,fieldsMap]
    refine Goal.witness (d:=d+96) p ?_
    simp only [Line.rename_ex,fieldsMap]
    refine Goal.witness (d:=d+84) a ?_
    simp only [Line.rename_ex,fieldsMap]
    refine Goal.witness (d:=d+72) y ?_
    rw [fieldsMap]
    exact z
  rw [← evalRow] at j
  exact pad (h.put (e:=d+132) l (j ((depth_rename ..).le.trans
    (test.size.trans (by decide))))) (by omega)

open private Union.single from Q5Bounds.Q5.Lower.Frontend.CodeSiteRankUnionFilterRead

/-- Read the ground row and its label, retaining the very history and value
used when the forced transition was inserted. -/
theorem read (row : Hit Γ (test.atRow (params w κ X U B T t) r) 51)
    (sz : price Q+64 ≤ K)
    (go : ∀ {m} {Δ : List (HF.Formula m)} {f : Fin n → Fin m}, Force.extend f Γ Δ →
      ∀ b c p a y, Pf Δ (op b c (f r)) 24 → Pf Δ (doubleton p p c) 24 →
      Pf Δ (Force.valid (w.map f) p) 24 →
      Pf Δ (forces (w.map f) p a y b (f κ) (f X) (f U) (f B) (f T) (f t)) 24 →
      Pf Δ (rename f Q) d) : Pf Γ Q (d+512) := by
  rw [evalRow] at row
  unfold clause at row
  refine pad (Union.single (d:=d+360) row sz ?_) (by omega)
  intro _ i h₁ s₁
  refine pad (Union.single (d:=d+288) h₁ s₁ ?_) (by omega)
  intro _ j h₂ s₂
  refine pad (Union.single (d:=d+216) h₂ s₂ ?_) (by omega)
  intro _ k h₃ s₃
  refine pad (Union.single (d:=d+144) h₃ s₃ ?_) (by omega)
  intro _ l h₄ s₄
  refine pad (Union.single (d:=d+96) h₄ s₄ ?_) (by omega)
  intro Ξ u h _
  unfold fields at h
  have split {P S Z : HF.Formula (n+5)} (a : Hit Ξ (andF P (andF S Z)) 0)
      (body : ∀ {Λ : List (HF.Formula (n+5))}, Force.extend id Ξ Λ →
        Pf Λ P 24 → Pf Λ S 24 → Hit Λ Z 0 → Pf Λ (rename
          (Fin.succ ∘ Fin.succ ∘ Fin.succ ∘ Fin.succ ∘ Fin.succ) Q) d) :
      Pf Ξ (rename (Fin.succ ∘ Fin.succ ∘ Fin.succ ∘ Fin.succ ∘ Fin.succ) Q)
        (d+96) := by
    let Λ := andF S Z :: Z :: Ξ
    have m : Force.extend id Ξ Λ := Atoms.EqLogic.keep (fun _ h => .tail _ (.tail _ h))
    have s : Hit Λ (andF S Z) 0 := ⟨get List.mem_cons_self,a.right.size⟩
    have b := body m (Order.extra _ (Order.extra _ a.left.pf)) s.left.pf
      ⟨get (.tail _ List.mem_cons_self),a.right.right.size⟩
    exact pad ((b.inlineProof (Order.extra _ a.right.pf)).inlineProof a.right.right.pf)
      (by omega)
  rw [Line.rename_comp,Line.rename_comp,Line.rename_comp,Line.rename_comp]
  refine split h ?_
  intro Λ g o tag rest
  have ext := comp i (comp j (comp k (comp l (comp u g))))
  have v := go ext 4 3 2 1 0 o tag rest.left.pf rest.right.pf
  exact v

end Dependent.Transition
end Q5Bounds.Frontend.SetProof.HeadForcing
end
