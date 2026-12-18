import Q5Bounds.Q5.Lower.Frontend.CodeDecide

/-! # Ground check laws shared by numeral decisions and numericity -/
noncomputable section
namespace Q5Bounds.Frontend.SetProof.Decide
open Q5Bounds.Q5.Lower
open LaverWA0 VonNeumannArithmetic
open CodeInduction
open Q5Bounds.Choice.SetForcing
open Superhuge.GroundTransfer
open SetArithmetic (rename two three)
open GraphKit (depth depth_rename depth_and depth_ex)
open Atoms.EqLogic (memAt eqAt carryActive carryEq)
open Force

variable {n m d e : Nat} {Γ : List (HF.Formula n)} {Δ : List (HF.Formula m)}
    {w : Site n} {p x t y a U z q : Fin n} {f : Fin n → Fin m}

open private Line.rename_ex Line.rename_and Line.rename_number Line.rename_comp
  from Q5Bounds.Q5.Lower.Frontend.CodeLineTheory

abbrev J : Nat := 2^245

def childAt (y a : Fin n) := ex (andF (.mem 0 a.succ) (checkAt y.succ 0))

def Children (Γ : List (HF.Formula n)) (w : Site n) : Prop :=
  ∀ {m : Nat} {Δ : List (HF.Formula m)} {f : Fin n → Fin m},
    Force.extend f Γ Δ → ∀ p z a y, Pf Δ (valid (w.map f) p) 512 →
      Pf Δ (checkAt z a) 512 → Pf Δ (child (w.map f) p y z) 512 → Pf Δ (childAt y a) J

def Realise (Γ : List (HF.Formula n)) (w : Site n) : Prop :=
  ∀ {m : Nat} {Δ : List (HF.Formula m)} {f : Fin n → Fin m},
    Force.extend f Γ Δ → ∀ p z a b y, Pf Δ (valid (w.map f) p) 512 →
      Pf Δ (checkAt z a) 512 → Pf Δ (.mem b a) 512 → Pf Δ (checkAt y b) 512 →
      Pf Δ (child (w.map f) p y z) J

def Live (Γ : List (HF.Formula n)) (w : Site n) : Prop :=
  ∀ {m : Nat} {Δ : List (HF.Formula m)} {f : Fin n → Fin m},
    Force.extend f Γ Δ → ∀ a y, Pf Δ (number a) 512 → Pf Δ (checkAt y a) 512 →
      Pf Δ (named (w.map f) y) J

def Total (Γ : List (HF.Formula n)) : Prop :=
  ∀ {m : Nat} {Δ : List (HF.Formula m)} {f : Fin n → Fin m},
    Force.extend f Γ Δ → ∀ a, Pf Δ (number a) 512 → Pf Δ (ex (checkAt 0 a.succ)) J

def Unique (Γ : List (HF.Formula n)) : Prop :=
  ∀ {m : Nat} {Δ : List (HF.Formula m)} {f : Fin n → Fin m},
    Force.extend f Γ Δ → ∀ a y z, Pf Δ (checkAt y a) 512 → Pf Δ (checkAt z a) 512 →
      Pf Δ (.eq y z) J

theorem renCheck (f : Fin n → Fin m) (y a : Fin n) :
    rename f (checkAt y a) = checkAt (f y) (f a) := by
  rw [checkAt,Line.rename_comp,SetArithmetic.three_map]; rfl

theorem renChild (f : Fin n → Fin m) (y a : Fin n) :
    rename f (childAt y a) = childAt (f y) (f a) := by
  rw [childAt,Line.rename_ex,Line.rename_and,renCheck]; rfl

theorem carryCheck (i : Force.extend f Γ Δ) (h : Pf Γ (checkAt y a) d) :
    Pf Δ (checkAt (f y) (f a)) d := by
  rw [← renCheck]; exact carry i h

theorem checkDepth (y a : Fin n) : depth (checkAt y a) ≤ 430 :=
  (depth_rename _ _).le.trans GraphKit.Checks.small

theorem childDepth (y a : Fin n) : depth (childAt y a) ≤ 440 := by
  have := checkDepth y.succ 0
  rw [childAt,depth_ex,depth_and,depth]
  omega

theorem childPrice (y a : Fin n) : price (childAt y a) + 64 ≤ K := by
  have := childDepth y a
  unfold price K
  omega

end Q5Bounds.Frontend.SetProof.Decide
end
