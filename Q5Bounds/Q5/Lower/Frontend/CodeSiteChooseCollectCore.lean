import Q5Bounds.Q5.Lower.Frontend.CodeSiteChooseCollectRead
import Q5Bounds.Q5.Lower.Frontend.CodeSiteChooseCollectVacant

/-! # Requesting one common bound for the rank or index test -/
noncomputable section
namespace Q5Bounds.Frontend.SetProof.Prepared.Bearing.HeadSite.Five.Mixing
open Q5Bounds.Q5.Lower
open LaverWA0 VonNeumannArithmetic
open CodeInduction CodeInduction.ForcedFinish
open SetArithmetic (rename two three)
open GraphKit
open Force (Pf get carry pad ap)
open private Line.rename_comp Line.rename_and Line.rename_ex Line.rename_number
  from Q5Bounds.Q5.Lower.Frontend.CodeLineTheory
open Q5Bounds.Frontend.SetProof.Order
open Order.Compose
open Q5Bounds.Theory (ordinalFormula)
variable {n m d : Nat} {Γ : List (HF.Formula n)} {Δ : List (HF.Formula m)}
  {Ω : List (HF.Formula 1)} {f : Fin 19 → Fin n} {b x c L N : Fin n}

open Q5Bounds.Choice.SetForcing.Term (rowF hasF unionF)
open Q5Bounds.Choice.SetForcing.Certificate (tripleF)
open GraphKit.Orders (stepF dep_fire inLevelF cutF dep_cut)
open Q5Bounds.Frontend.SetProof.Decide
variable {M V H B D η e w τ i p y a δ T g t ρ U C : Fin n} {Q : HF.Formula n}

open GraphKit.Orders (coordinateF dep_coord dep_in)
open GraphKit.Orders (regularF)
variable {s r : Fin n}
variable {θ α β j x' a' b' : Fin n}
open Greatest.Permutation (openRow)

namespace Collect
open GroundRules (Rule Ready)
open private renameId from Q5Bounds.Q5.Lower.Frontend.CodeSetBlock
variable {index : Bool}

def rulesFor (index : Bool) : List Rule :=
  CollectBounds.rules (predicate index) (by decide) (size index)

def rules : List Rule := rulesFor false ++ rulesFor true

theorem useRules (h : Ready Γ rules) (index : Bool) : Ready Γ (rulesFor index) := by
  apply h.restrict
  intro x m
  cases index
  · exact List.mem_append.mpr (.inl m)
  · exact List.mem_append.mpr (.inr m)

def Take (Γ : List (HF.Formula n)) (index : Bool) (B D η e θ α : Fin n)
    (Q : HF.Formula n) (d : Nat) : Prop :=
  ∀ {v} {Ξ : List (HF.Formula v)} {f : Fin n → Fin v}, Force.extend f Γ Ξ →
    ∀ β, Pf Ξ (.mem β (f θ)) 24 → Pf Ξ (.mem (f α) β) 24 →
      Covers Ξ index (f B) (f D) (f η) (f e) (f θ) β → Pf Ξ (rename f Q) d

theorem Take.map {u : Fin n → Fin m} (b : Take Γ index B D η e θ α Q d)
    (a : Force.extend u Γ Δ) :
    Take Δ index (u B) (u D) (u η) (u e) (u θ) (u α) (rename u Q) d := by
  intro v Ξ f j z p q r
  rw [Line.rename_comp]
  exact b (Force.comp a j) z p q r

theorem Take.push (b : Take Γ index B D η e θ α Q d) (P : HF.Formula n) :
    Take (P :: Γ) index B D η e θ α Q d := by
  have h : Take (P :: Γ) index B D η e θ α (rename id Q) d := b.map (Joint.push Γ P)
  rw [renameId] at h
  exact @h

def WithLevel (Γ : List (HF.Formula n)) (B D η e : Fin n) : Prop :=
  ∀ {m} {Δ : List (HF.Formula m)} {j : Fin n → Fin m}, Force.extend j Γ Δ →
    ∀ (index : Bool) (θ α V : Fin m), Pf Δ (stageTest index θ) 0 → Pf Δ (.mem α θ) 24 →
      Pf Δ (.mem (j η) θ) 0 → Pf Δ (level θ V) 0 →
      ∀ {Q : HF.Formula m} {d : Nat}, depth Q ≤ 430 →
        Take Δ index (j B) (j D) (j η) (j e) θ α Q d → Pf Δ Q (d+2^233)

theorem WithLevel.map {u : Fin n → Fin m} (b : WithLevel Γ B D η e)
    (a : Force.extend u Γ Δ) :
    WithLevel Δ (u B) (u D) (u η) (u e) :=
  fun r => b (Force.comp a r)

private theorem trivialBound (test : Pf Γ (stageTest index θ) 0)
    (lt : Pf Γ (.mem α θ) 24) (sz : depth Q ≤ 430)
    (b : Take Γ index B D η e θ α Q d)
    (cv : ∀ {m} {Δ : List (HF.Formula m)} {j : Fin n → Fin m}, Force.extend j Γ Δ →
      ∀ β, Covers Δ index (j B) (j D) (j η) (j e) (j θ) β) :
    Pf Γ Q (d+147) := by
  let P := andF (.mem α.succ 0) (.mem 0 θ.succ)
  let i := added P Γ
  have h := supportLimit (regularOf test) lt
  have u := b i 0 h.opened.right.pf h.opened.left.pf (cv i 0)
  exact pad (h.elim (p:=Q) (done u) sz) (by omega)

private theorem afterHead (k : SupportData Γ B D s η δ)
    (w : WithLevel Γ B D η e) (test : Pf Γ (stageTest index θ) 0)
    (lt : Pf Γ (.mem α θ) 24) (later : Pf Γ (.mem η θ) 0)
    (sz : depth Q ≤ 430) (b : Take Γ index B D η e θ α Q d) :
    Pf Γ Q (d+2^234) := by
  let P := ex (level θ.succ 0)
  have s₀ : depth P ≤ 200 := by
    have v := levelDepth θ.succ 0
    rw [show P = ex (level θ.succ 0) from rfl,depth_ex]; omega
  let i := Joint.push Γ P
  let j := added (level θ.succ 0) (P :: Γ)
  have h : Hit (P :: Γ) P 0 := ⟨get List.mem_cons_self,Order.Compose.small s₀⟩
  let a := Force.comp i j
  have yes := w a index θ.succ α.succ 0 (carryStage a test) (carry a lt)
    (carry a later) h.opened.pf (Q:=rename Fin.succ Q) (d:=d) ((depth_rename _ _).le.trans sz) (b.map a)
  have u := h.elim (p:=Q) (done yes) sz
  let t := Joint.push Γ (Force.N P)
  have no := trivialBound (extra _ test) (extra _ lt) sz (b.push (Force.N P))
    (fun j β => noLevel ((k.map t).map j) (by
      have v : Pf (Force.N P :: Γ) (missing θ) 0 := get List.mem_cons_self
      have z := carry j v
      rw [renMissing] at z
      exact z))
  exact pad (excluded s₀ sz u no) (by omega)

theorem toCommon (k : SupportData Γ B D s η δ) (w : WithLevel Γ B D η e) :
    Common Γ B D η e := by
  intro m Δ f u index θ α test lt Q d sz z
  have b : Take Δ index (f B) (f D) (f η) (f e) θ α Q d := z
  let P := HF.Formula.mem (f η) θ
  let i := Joint.push Δ P
  have yes := afterHead (k.map (Force.comp u i)) (w.map (Force.comp u i)) (extra P test)
    (extra P lt) (get List.mem_cons_self) sz (b.push P)
  have no := trivialBound (extra _ test) (extra _ lt) sz (b.push (Force.N P))
    (fun j β => noEarly (carry j (get (u:=Force.N P) List.mem_cons_self)))
  exact pad (excluded (P:=P) (of_decide_eq_true rfl) sz yes no) (by omega)

end Collect

end Q5Bounds.Frontend.SetProof.Prepared.Bearing.HeadSite.Five.Mixing
end
