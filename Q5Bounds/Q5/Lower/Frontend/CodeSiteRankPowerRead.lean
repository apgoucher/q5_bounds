import Q5Bounds.Q5.Lower.Frontend.CodeSiteRankPowerPositive
import Q5Bounds.Q5.Lower.Frontend.CodeSiteRankUnionFilterRead

/-! # The row selected at the actual ambient subset
Exposing a selected row supplies both a literal activation and the
assertion about all future common extensions. -/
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
open CodeInduction.ForcedFinish
open private Line.rename_and Line.rename_ex Line.rename_comp
  from Q5Bounds.Q5.Lower.Frontend.CodeLineTheory
variable {n m d h : Nat} {Γ : List (HF.Formula n)} {Δ : List (HF.Formula m)}
  {w : Site n} {f : Fin n → Fin m} {Ω : List (HF.Formula 1)}
  {W κ L b M U x y c p : Fin n} {q : HF.Formula n}
open Measure.Pinned (targetSite)
open Prepared.Bearing.HeadSite (expanded)
open Atoms.EqLogic (activeDepth)
variable {α : Fin 19 → Fin n} {s r t z u v a j : Fin n}

open Force (tr valid edge carryValid carryEdge carryTr N)
open Atoms.EqLogic (eqAt memAt active carryEq)
open Foundation (carryMem)
namespace Power
variable {b : Fin n}

open SetArithmetic (three)
open Order.Compose (sub iffF)
variable {J : Fin n}
local notation "op" => VonNeumannArithmetic.ordered

variable {θ q0 H : Fin n}
namespace Recode

variable {Q : HF.Formula n}

private theorem fields (h : Hit Γ (dataAt w q0 y u r x c s) 0)
    (body : ∀ {Δ : List (HF.Formula n)}, Force.extend id Γ Δ →
      Pf Δ (op x c r) 24 → Pf Δ (doubleton s s c) 24 →
      Pf Δ (Force.valid w s) 24 → Pf Δ (named w x) 24 →
      Pf Δ (Atoms.EqLogic.active w s x u) 24 →
      Pf Δ (positive w q0 s x y) 24 → Pf Δ Q d) : Pf Γ Q (72+d) := by
  let P := andF (op x c r) (doubleton s s c)
  let A := andF (Force.valid w s) (named w x)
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

theorem Sheet.useRow (h : Sheet Γ w q0 y u H z) (l : Pf Γ (.mem r z) 24) (size : price Q+64 ≤ K)
    (body : ∀ {m} {Δ : List (HF.Formula m)} {f : Fin n → Fin m}, Force.extend f Γ Δ →
      ∀ x c s, Pf Δ (op x c (f r)) 24 → Pf Δ (doubleton s s c) 24 →
      Pf Δ (Force.valid (w.map f) s) 24 → Pf Δ (named (w.map f) x) 24 →
      Pf Δ (Atoms.EqLogic.active (w.map f) s x (f u)) 24 →
      Pf Δ (positive (w.map f) (f q0) s x (f y)) 24 → Pf Δ (rename f Q) d) :
    Pf Γ Q (d+512) := by
  have a := h.selected l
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

theorem opening {P : HF.Formula (n+1)} (_ : Hit Γ (ex P) d) :
    Force.extend Fin.succ Γ (P :: Γ.map (rename Fin.succ)) := Order.added P Γ

private theorem Sheet.clean (h : Sheet Γ w q0 y u H z) (E : Order.EqEnv Γ)
    (o : Pf Γ (op b a r) 24) (l : Pf Γ (.mem r z) 24) :
    Pf Γ (Family.entryClauses w.carrier w.names b a) 4608 := by
  refine h.useRow (d:=4096) l (of_decide_eq_true rfl) ?_
  intro m Δ f i x c s k tag vs live _ _
  exact Union.Read.clean (w:=w.map f) (z:=f b) (c:=f a)
    (E.map i) k (carry i o) tag vs live

theorem Sheet.live (h : Sheet Γ w q0 y u H z) (E : Order.EqEnv Γ) : Live.Rows Γ w z := by
  intro m Δ f i x c e
  have k := Hit.mk e ((Graph.entDepth ..).trans (by decide))
  have j := comp i (opening k)
  have a := (h.map j).clean (r:=0) (b:=x.succ) (a:=c.succ) (E.map j)
    k.opened.left.pf k.opened.right.pf
  exact pad (k.elim (p:=Family.entryClauses (f w.carrier) (f w.names) x c)
    (e:=4608) (done a) (of_decide_eq_true rfl)) (by decide)

end Recode
end Power
end Q5Bounds.Frontend.SetProof.Search.Reflection.Operation.Forward.Joint.Lookup.Listing
end
