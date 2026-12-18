import Q5Bounds.Q5.Lower.Frontend.CodeSiteRankUnionFilter

/-! # Read the guard and two consecutive activations of a filtered row -/
noncomputable section
namespace Q5Bounds.Frontend.SetProof.Search.Reflection.Operation.Forward.Joint.Lookup.Listing.Union
open Q5Bounds.Q5.Lower
open LaverWA0 VonNeumannArithmetic
open CodeInduction CodeInduction.ForcedFinish
open SetArithmetic (rename three)
open GraphKit (depth depth_and depth_ex depth_rename)
open Order.Compose (Hit Goal done sub iffF)
open Force (Pf K Site named valid get ap pad carry comp)
open Atoms.EqLogic (active activeDepth)
open private Line.rename_and Line.rename_ex Line.rename_comp
  from Q5Bounds.Q5.Lower.Frontend.CodeLineTheory
variable {n m d e : Nat} {Γ : List (HF.Formula n)} {Δ : List (HF.Formula m)}
  {w : Site n} {f : Fin n → Fin m} {Ω : List (HF.Formula 1)}
  {r u z c s v A Z : Fin n} {Q : HF.Formula n}
local notation "op" => VonNeumannArithmetic.ordered

private theorem withParts (h : Hit Γ (parts w u r z c s v) 0)
    (body : ∀ {Δ : List (HF.Formula n)}, Force.extend id Γ Δ →
      Pf Δ (op z c r) 24 → Pf Δ (doubleton s s c) 24 →
      Pf Δ (Force.valid w s) 24 → Pf Δ (named w z) 24 →
      Pf Δ (Atoms.EqLogic.active w s v u) 24 → Pf Δ (Atoms.EqLogic.active w s z v) 24 →
      Pf Δ Q d) : Pf Γ Q (72+d) := by
  let P := andF (op z c r) (doubleton s s c)
  let H := andF (Force.valid w s) (named w z)
  let R := andF (Atoms.EqLogic.active w s v u) (Atoms.EqLogic.active w s z v)
  let Δ := P :: H :: R :: Γ
  have i : Force.extend id Γ Δ := Atoms.EqLogic.keep fun _ j => .tail _ (.tail _ (.tail _ j))
  unfold parts at h
  have a : Hit Δ P 0 := ⟨get List.mem_cons_self,h.left.size⟩
  have b : Hit Δ H 0 := ⟨get (.tail _ List.mem_cons_self),h.right.left.size⟩
  have c' : Hit Δ R 0 := ⟨get (.tail _ (.tail _ List.mem_cons_self)),h.right.right.size⟩
  unfold P at a
  unfold H at b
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

private theorem single {P : HF.Formula (n+1)} (h : Hit Γ (ex P) e)
    (size : price Q + 64 ≤ K)
    (body : ∀ {Δ : List (HF.Formula (n+1))}, Force.extend Fin.succ Γ Δ →
      Hit Δ P 0 → price (rename Fin.succ Q) + 64 ≤ K → Pf Δ (rename Fin.succ Q) d) :
    Pf Γ Q (max e d + 48) := by
  have s : price (rename Fin.succ Q) + 64 ≤ K := by rw [price,depth_rename]; exact size
  exact h.pf.exE (body (Order.added P Γ) h.opened s) (Order.room h.size) size

theorem Rows.useRow (h : Rows Γ w u A Z) (l : Pf Γ (.mem r Z) e) (size : price Q+64 ≤ K)
    (body : ∀ {m} {Δ : List (HF.Formula m)} {f : Fin n → Fin m}, Force.extend f Γ Δ →
      ∀ z c s v, Pf Δ (op z c (f r)) 24 → Pf Δ (doubleton s s c) 24 →
      Pf Δ (Force.valid (w.map f) s) 24 → Pf Δ (named (w.map f) z) 24 →
      Pf Δ (Atoms.EqLogic.active (w.map f) s v (f u)) 24 →
      Pf Δ (Atoms.EqLogic.active (w.map f) s z v) 24 → Pf Δ (rename f Q) d) :
    Pf Γ Q (max d e+1024) := by
  have a := h.selected l
  unfold test at a
  refine pad (single (d:=d+384) a size ?_) (by omega)
  intro Δ i g size₁
  refine pad (single (d:=d+288) g size₁ ?_) (by omega)
  intro Θ j h₁ size₂
  refine pad (single (d:=d+192) h₁ size₂ ?_) (by omega)
  intro Ψ k h₂ size₃
  refine pad (single (d:=d+96) h₂ size₃ ?_) (by omega)
  intro Ξ t h₃ _
  refine pad (withParts (d:=d) h₃ ?_) (by omega)
  intro Λ u₁ o jc va nz l₁ l₂
  rw [Line.rename_comp,Line.rename_comp,Line.rename_comp]
  exact body (comp i (comp j (comp k (comp t u₁)))) 3 2 1 0 o jc va nz l₁ l₂

end Q5Bounds.Frontend.SetProof.Search.Reflection.Operation.Forward.Joint.Lookup.Listing.Union
end
