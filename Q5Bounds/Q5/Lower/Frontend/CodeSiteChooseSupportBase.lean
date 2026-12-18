import Q5Bounds.Q5.Lower.Frontend.CodeSiteChooseTyped
import Q5Bounds.Q5.Lower.Frontend.ForcingJointGuardedRowRank

/-! # Parameters and common bounds of the mixed support

A common bound is used only at a regular stage θ. Its use for an
image requires η ∈ θ. This lets the same assertion apply when the
new rows are above θ and no image can contribute there.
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

open PinBuild
variable {θ α β : Fin n}

structure SupportData (Γ : List (HF.Formula n)) (B D s η δ : Fin n) : Prop where
  laws : Joint.Ordinals.Inputs Γ
  source : Pf Γ (Pin.carrier B s) 48
  target : Pf Γ (Pin.carrier D δ) 48
  /-- An image selector is at the previous stage, a history selector at the cut itself. -/
  small : Pf Γ (.mem s η) 566 ∨ s = η

theorem SupportData.map {j : Fin n → Fin m}
    (h : SupportData Γ B D s η δ) (u : Force.extend j Γ Δ) :
    SupportData Δ (j B) (j D) (j s) (j η) (j δ) :=
  ⟨h.laws.map u,carryCarrier u h.source,carryCarrier u h.target,h.small.imp (fun p => by
    have q := carry u p
    exact q) (congrArg j)⟩

/-- In either case a new row lies strictly above the selector stage. -/
theorem SupportData.below {l : Nat} (h : SupportData Γ B D s η δ)
    (ord : Pf Γ (ordinalFormula θ) d) (later : Pf Γ (.mem η θ) l) :
    Pf Γ (.mem s θ) (max (max d l) 566 + 30) := by
  rcases h.small with lt | rfl
  · exact Order.Compose.trans ord later lt
  · exact pad later (by omega)

def supportAt (index : Bool) (y θ β : Fin n) :=
  if index then idx y θ β else rank y θ β

def stageTest (index : Bool) (θ : Fin n) :=
  if index then coordinateF θ else regularF θ

/-- Only the coordinates above the retained head need the image bound. -/
def Covers (Γ : List (HF.Formula n)) (index : Bool) (B D η e θ β : Fin n) : Prop :=
  ∀ {m} {Δ : List (HF.Formula m)} {j : Fin n → Fin m}, Force.extend j Γ Δ →
    ∀ p y, Pf Δ (.mem (j η) (j θ)) 0 → Pf Δ (.mem p (j B)) 144 →
      Pf Δ (.mem y (j D)) 144 → Pf Δ (entry (j e) p y) 144 →
      Hit Δ (supportAt index y (j θ) (j β)) (2^234)

theorem Covers.map {j : Fin n → Fin m} {index : Bool}
    (h : Covers Γ index B D η e θ β) (u : Force.extend j Γ Δ) :
    Covers Δ index (j B) (j D) (j η) (j e) (j θ) (j β) :=
  fun r => h (Force.comp u r)

/-- Choose a common support bound, strictly above a prior bound for the head.
The two applications use the rank and the index parts of raw support. -/
def Common (Γ : List (HF.Formula n)) (B D η e : Fin n) : Prop :=
  ∀ {m} {Δ : List (HF.Formula m)} {j : Fin n → Fin m}, Force.extend j Γ Δ →
    ∀ (index : Bool) (θ α : Fin m), Pf Δ (stageTest index θ) 0 → Pf Δ (.mem α θ) 24 →
      ∀ {Q : HF.Formula m} {d : Nat}, depth Q ≤ 430 →
        (∀ {v} {Ξ : List (HF.Formula v)} {f : Fin m → Fin v}, Force.extend f Δ Ξ →
          ∀ β, Pf Ξ (.mem β (f θ)) 24 → Pf Ξ (.mem (f α) β) 24 →
            Covers Ξ index (f (j B)) (f (j D)) (f (j η)) (f (j e)) (f θ) β →
            Pf Ξ (rename f Q) d) → Pf Δ Q (d+2^239)

theorem Common.map {j : Fin n → Fin m}
    (h : Common Γ B D η e) (u : Force.extend j Γ Δ) :
    Common Δ (j B) (j D) (j η) (j e) :=
  fun r => h (Force.comp u r)

theorem renSupported (j : Fin n → Fin m) (index : Bool) :
    rename j (supportAt index y θ β) = supportAt index (j y) (j θ) (j β) := by
  cases index
  · exact renRank ..
  · exact renIdx ..

theorem supportSize (index : Bool) (y θ β : Fin n) :
    depth (supportAt index y θ β) ≤ 100 := by
  cases index
  · have l := dep_in (0 : Fin (n+1)) θ.succ
    have r := dep_in (0 : Fin (n+1)) β.succ
    simp only [supportAt,Bool.false_eq_true,if_false,rank,depth]
    omega
  · exact of_decide_eq_true rfl

end Q5Bounds.Frontend.SetProof.Prepared.Bearing.HeadSite.Five.Mixing
end
