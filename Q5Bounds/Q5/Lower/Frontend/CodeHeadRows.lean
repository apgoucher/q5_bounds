import Q5Bounds.Q5.Lower.Frontend.CodeHeadCheck
import Q5Bounds.Q5.Lower.Frontend.CodeSiteRankPowerComparison

/-! # Single-condition tags for unrestricted forced subsets -/
noncomputable section
namespace Q5Bounds.Frontend.SetProof.HeadForcing
open Q5Bounds.Q5.Lower
open LaverWA0 VonNeumannArithmetic
open CodeInduction CodeInduction.ForcedFinish
open SetArithmetic (rename two three)
open GraphKit (depth depth_and depth_ex depth_rename)
open Force (Pf K Site get pad ap carry comp checkAt edge carryEdge carryValid)
open Atoms.EqLogic (active eqAt memAt carryActive carryEq)
open Foundation (carryMem)
open Order.Compose (Hit Goal done)
open private Line.rename_and Line.rename_ex Line.rename_comp
  from Q5Bounds.Q5.Lower.Frontend.CodeLineTheory
variable {n m d e : Nat} {Γ : List (HF.Formula n)} {Δ : List (HF.Formula m)}
  {w : Site n} {f : Fin n → Fin m} {Ω : List (HF.Formula 1)}
  {C D p q r t B s y x h a v b U J H z : Fin n} {Q : HF.Formula n}
open Search.Reflection.Operation.Forward.Joint.Lookup.Listing
open Power.Recode (positive positiveMap positiveSize consequence consequenceMap consequenceSize)
open Decide
open Atoms.EqLogic (activeDepth included carryIncl)
open Order.Compose (sub)
variable {u c q0 : Fin n}
local notation "op" => VonNeumannArithmetic.ordered

namespace Normal
def dataAt (w : Site n) (q y u r x c s : Fin n) : HF.Formula n :=
  andF (andF (op x c r) (doubleton s s c))
    (andF (andF (Force.valid w s) (edge w s q))
      (andF (Atoms.EqLogic.active w s x u) (positive w q s x y)))

def test (w : Site n) (q y u r : Fin n) : HF.Formula n :=
  ex (ex (ex (dataAt (((w.map Fin.succ).map Fin.succ).map Fin.succ)
    q.succ.succ.succ y.succ.succ.succ u.succ.succ.succ r.succ.succ.succ 2 1 0)))

theorem dataMap (f : Fin n → Fin m) :
    rename f (dataAt w q0 y u r x c s) =
      dataAt (w.map f) (f q0) (f y) (f u) (f r) (f x) (f c) (f s) := by
  simp only [dataAt,Line.rename_and,positiveMap]
  rfl

theorem testMap (f : Fin n → Fin m) :
    rename f (test w q0 y u r) = test (w.map f) (f q0) (f y) (f u) (f r) := by
  simp only [test,Line.rename_ex,dataMap]
  rfl

theorem dataSize (w : Site n) (q y u r x c s : Fin n) :
    depth (dataAt w q y u r x c s) ≤ 110 := by
  have a := activeDepth w s x u
  have b := positiveSize w q s x y
  have o := Graph.ordDepth x c r
  have j : depth (doubleton s s c) ≤ 30 := of_decide_eq_true rfl
  simp only [dataAt,depth_and,Atoms.EqLogic.edgeDepth,Force.valid,depth]
  omega

theorem testSize (w : Site n) (q y u r : Fin n) :
    depth (test w q y u r) ≤ 120 := by
  unfold test
  rw [depth_ex,depth_ex,depth_ex]
  exact Nat.le_trans (Nat.add_le_add_right (Nat.add_le_add_right
    (Nat.add_le_add_right (dataSize ..) 3) 3) 3) (by decide)

def rows : BoundedName.Test 5 :=
  ⟨test (n:=6) ⟨4,5,4⟩ 1 2 3 0,by decide,(testSize ..).trans (by decide)⟩

def args (w : Site n) (q y u : Fin n) : Fin 5 → Fin n :=
  Fin.cases q (Fin.cases y (three u w.carrier w.order))

theorem evalRow (w : Site n) (q y u r : Fin n) :
    rows.atRow (args w q y u) r = test w q y u r := by
  unfold BoundedName.Test.atRow rows
  dsimp only
  rw [testMap]
  rfl

structure Sheet (Γ : List (HF.Formula n)) (w : Site n) (q y u H z : Fin n) : Prop where
  table : BoundedName.Table Γ rows (args w q y u) H z

theorem Sheet.map (h : Sheet Γ w q0 y u H z) (i : Force.extend f Γ Δ) :
    Sheet Δ (w.map f) (f q0) (f y) (f u) (f H) (f z) := by
  have v := h.table.map i
  have e : f ∘ args w q0 y u = args (w.map f) (f q0) (f y) (f u) :=
    funext (Fin.cases rfl (Fin.cases rfl (Fin.cases rfl (Fin.cases rfl (Fin.cases rfl (fun i => Fin.elim0 i))))))
  rw [e] at v
  exact ⟨v⟩

theorem Sheet.selected (h : Sheet Γ w q0 y u H z) (l : Pf Γ (.mem r z) 24) :
    Hit Γ (test w q0 y u r) 51 := by
  rw [← evalRow]
  exact h.table.selected l

theorem Sheet.put (h : Sheet Γ w q0 y u H z) (l : Pf Γ (.mem r H) d)
    (o : Pf Γ (op x c r) d) (tag : Pf Γ (doubleton s s c) d) (vs : Pf Γ (Force.valid w s) d)
    (below : Pf Γ (edge w s q0) d) (act : Pf Γ (Atoms.EqLogic.active w s x u) d)
    (p : Pf Γ (positive w q0 s x y) d) : Pf Γ (.mem r z) (d+160) := by
  have b : Goal Γ (dataAt w q0 y u r x c s) (d+72) := by
    unfold dataAt
    exact (((done o).leftRight (done tag)).leftRight
      (((done vs).leftRight (done below)).leftRight ((done act).leftRight (done p)))).raise
      (by omega)
  have a : Goal Γ (test w q0 y u r) (d+108) := by
    unfold test
    refine Goal.witness (d:=d+96) x ?_
    rw [Line.rename_ex]
    refine Goal.witness (d:=d+84) c ?_
    simp only [Line.rename_ex]
    refine Goal.witness (d:=d+72) s ?_
    simp only [dataMap]
    exact b
  exact pad (h.table.put (e:=d+108) l (by rw [evalRow]; exact a ((testSize ..).trans (by decide)))) (by omega)

private theorem fields (h : Hit Γ (dataAt w q0 y u r x c s) 0)
    (body : ∀ {Δ : List (HF.Formula n)}, Force.extend id Γ Δ →
      Pf Δ (op x c r) 24 → Pf Δ (doubleton s s c) 24 →
      Pf Δ (Force.valid w s) 24 → Pf Δ (edge w s q0) 24 →
      Pf Δ (Atoms.EqLogic.active w s x u) 24 →
      Pf Δ (positive w q0 s x y) 24 → Pf Δ Q d) : Pf Γ Q (72+d) := by
  let P := andF (op x c r) (doubleton s s c)
  let A := andF (Force.valid w s) (edge w s q0)
  let R := andF (Atoms.EqLogic.active w s x u) (positive w q0 s x y)
  let Δ := P :: A :: R :: Γ
  have i : Force.extend id Γ Δ := Atoms.EqLogic.keep fun _ j => .tail _ (.tail _ (.tail _ j))
  unfold dataAt at h
  have a : Hit Δ P 0 := ⟨get List.mem_cons_self,h.left.size⟩
  have b : Hit Δ A 0 := ⟨get (.tail _ List.mem_cons_self),h.right.left.size⟩
  have c' : Hit Δ R 0 := ⟨get (.tail _ (.tail _ List.mem_cons_self)),h.right.right.size⟩
  unfold P at a
  unfold A at b
  unfold R at c'
  apply (body i a.left.pf a.right.pf b.left.pf b.right.pf c'.left.pf c'.right.pf).supplyAll le_rfl
  intro p hp
  rcases List.mem_cons.mp hp with rfl|hp
  · exact pad h.left.pf (by decide)
  rcases List.mem_cons.mp hp with rfl|hp
  · exact pad h.right.left.pf (by decide)
  rcases List.mem_cons.mp hp with rfl|hp
  · exact pad h.right.right.pf (by decide)
  exact get hp

open private Union.single from Q5Bounds.Q5.Lower.Frontend.CodeSiteRankUnionFilterRead

theorem read (a : Hit Γ (test w q0 y u r) 51) (size : price Q+64 ≤ K)
    (body : ∀ {m} {Δ : List (HF.Formula m)} {f : Fin n → Fin m}, Force.extend f Γ Δ →
      ∀ x c s, Pf Δ (op x c (f r)) 24 → Pf Δ (doubleton s s c) 24 →
      Pf Δ (Force.valid (w.map f) s) 24 → Pf Δ (edge (w.map f) s (f q0)) 24 →
      Pf Δ (Atoms.EqLogic.active (w.map f) s x (f u)) 24 →
      Pf Δ (positive (w.map f) (f q0) s x (f y)) 24 → Pf Δ (rename f Q) d) :
    Pf Γ Q (d+512) := by
  unfold test at a
  refine pad (Union.single (d:=d+288) a size ?_) (by omega)
  intro Δ i g size₁
  refine pad (Union.single (d:=d+192) g size₁ ?_) (by omega)
  intro Θ j h₁ size₂
  refine pad (Union.single (d:=d+96) h₁ size₂ ?_) (by omega)
  intro Ψ k h₂ _
  refine pad (fields (d:=d) h₂ ?_) (by omega)
  intro Λ u₁ o jc va nz l₁ l₂
  rw [Line.rename_comp,Line.rename_comp]
  exact body (comp i (comp j (comp k u₁))) 2 1 0 o jc va nz l₁ l₂

end Normal

end Q5Bounds.Frontend.SetProof.HeadForcing
end
