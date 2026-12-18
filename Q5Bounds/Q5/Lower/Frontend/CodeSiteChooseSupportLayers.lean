import Q5Bounds.Q5.Lower.Frontend.CodeSiteChooseSupportBase
import Q5Bounds.Q5.Lower.Frontend.CodeJointLiveRegular

/-! # Four levels above a common support bound

The regularity test supplies all levels strictly below θ even when the
caller has not supplied a set coding Vθ. Four successive enlargements
put an entire ordered-pair row into one common level still below θ.
-/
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

open private renameId from Q5Bounds.Q5.Lower.Frontend.CodeSetBlock
open private Rank.atLayers from Q5Bounds.Q5.Lower.Frontend.CodeRowRank

theorem supportLimit (reg : Pf Γ (regularF θ) 24) (lt : Pf Γ (.mem β θ) 24) :
    Hit Γ (ex (andF (.mem β.succ 0) (.mem 0 θ.succ))) 99 := by
  have r := Hit.mk reg (Order.Compose.small (regDepth ..))
  rw [regularF,GraphKit.Orders.regular,Line.rename_and] at r
  have p : Hit Γ (.all (.imp (.mem 0 θ.succ)
      (ex (andF (.mem 1 0) (.mem 0 θ.succ.succ))))) 96 := r.right.right.left
  exact (p.atSlot β).ap lt

theorem supportLayer (k : Ground Γ) (reg : Pf Γ (regularF θ) 24)
    (lt : Pf Γ (.mem β θ) 24) : Rank.Layer Γ β := by
  have r := Hit.mk reg (Order.Compose.small (regDepth ..))
  rw [regularF,GraphKit.Orders.regular,Line.rename_and] at r
  have p := r.right.right.right.atSlot β
  simp only [rename,Line.rename_ex,Line.rename_and,Line.rename_comp,SetArithmetic.two_map,
    SetArithmetic.three_map] at p
  have v : Hit Γ (Search.Reflection.Operation.Forward.Joint.Live.request β θ) 99 := p.ap lt
  have s : depth (ex (level β.succ 0)) ≤ 430 := by
    rw [depth_ex]
    have d := levelDepth β.succ 0
    omega
  refine ⟨k,pad (ordinalDown (ordOfReg reg) lt) (by decide),?_,s⟩
  refine pad (v.elim (p:=ex (level β.succ 0)) (e:=36) ?_ s) (by decide)
  rw [Line.rename_ex,renLevel]
  apply Goal.witness 0
  rw [renLevel]
  exact done v.opened.left.pf

private theorem moreLevels {l : Nat} (k : Ground Γ) (reg : Pf Γ (regularF θ) 24)
    (prev : Rank.Steps Γ β r l) (lt : Pf Γ (.mem r θ) 24)
    (nxt : Nat) (sz : depth Q ≤ 430)
    (body : ∀ {m} {Δ : List (HF.Formula m)} {u : Fin n → Fin m}, Force.extend u Γ Δ →
      ∀ z, Rank.Steps Δ (u β) z (l+nxt) → Pf Δ (.mem z (u θ)) 24 → Pf Δ (rename u Q) d) :
    Pf Γ Q (d+147*nxt) := by
  induction nxt generalizing n l with
  | zero =>
    have i : Force.extend id Γ Γ := by intro p h; rwa [renameId]
    have h := body i r prev lt
    rw [renameId] at h
    exact h
  | succ nxt ih =>
    let P := andF (.mem r.succ 0) (.mem 0 θ.succ)
    let i := added P Γ
    have h := supportLimit reg lt
    have g := carry i reg
    rw [renReg] at g
    have step := (prev.map i).next h.opened.left.pf (supportLayer (k.map i) g h.opened.right.pf)
    refine pad (h.elim (p:=Q) (e:=d+147*nxt) ?_ sz) (by omega)
    apply done
    refine ih (k.map i) g step h.opened.right.pf ((depth_rename ..).le.trans sz) ?_
    intro m Δ u j z st inside
    rw [show l+1+nxt = l+nxt.succ by omega] at st
    rw [Line.rename_comp]
    exact body (Force.comp i j) z st inside

theorem fourLevels (k : Ground Γ) (reg : Pf Γ (regularF θ) 24)
    (lt : Pf Γ (.mem β θ) 24) (sz : depth Q ≤ 430)
    (body : ∀ {m} {Δ : List (HF.Formula m)} {u : Fin n → Fin m}, Force.extend u Γ Δ →
      ∀ z, Rank.Steps Δ (u β) z 4 → Pf Δ (.mem z (u θ)) 24 → Pf Δ (rename u Q) d) :
    Pf Γ Q (d+588) :=
  moreLevels k reg Rank.Steps.nil lt 4 sz body

theorem retainRank (layer : Rank.Layer Γ β) (steps : Rank.Steps Γ β r d)
    (low : Pf Γ (inLevelF w α) 28) (lt : Pf Γ (.mem α β) 24) :
    Pf Γ (inLevelF w r) (2^100+1024*(d+1)) := by
  induction steps with
  | nil => exact Order.Compose.mono layer.ground layer.ordinal layer.existsLevel lt low
  | next _ j a ih =>
    exact pad (Order.Compose.mono a.ground a.ordinal a.existsLevel j ih) (by omega)

theorem buildRank (layer : Rank.Layer Γ β) (steps : Rank.Steps Γ β r 4)
    (lt : Pf Γ (.mem τ β) 24) (row : Hit Γ (rowF w τ i x a) 0)
    (ix : Pf Γ (.mem i τ) 0) (nx : Pf Γ (inLevelF x τ) 0) (na : Pf Γ (inLevelF a τ) 0) :
    Pf Γ (inLevelF w r) (2^120) := by
  cases steps with
  | next three i₄ d₄ =>
    cases three with
    | next two i₃ d₃ =>
      cases two with
      | next one i₂ d₂ =>
        cases one with
        | next zero first d₁ =>
          cases zero
          exact Rank.atLayers layer d₁ d₂ d₃ d₄ lt first i₂ i₃ i₄ row ix nx na

end Q5Bounds.Frontend.SetProof.Prepared.Bearing.HeadSite.Five.Mixing
end
