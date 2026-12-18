import Q5Bounds.Q5.Lower.Frontend.CodeSetAtoms

/-! # The equality equation on the four fresh atomic slots -/
noncomputable section
namespace Q5Bounds.Frontend.SetProof.Atoms
open Q5Bounds.Q5.Lower
open LaverWA0 VonNeumannArithmetic
open Q5Bounds.Choice.SetForcing
open CodeInduction Force
open SetArithmetic (rename two)
open GraphKit (depth depth_and)
open private Line.rename_and from Q5Bounds.Q5.Lower.Frontend.CodeLineTheory
open private extension from Q5Bounds.Q5.Lower.Frontend.CodeSetAtoms

variable {n m d e : Nat} {Γ : List (HF.Formula n)} {Δ : List (HF.Formula m)}
    {w : Site n} {p q x y z : Fin n} {f : Fin n → Fin m}

namespace EqLogic

def eqAt (w : Site n) (p x y : Fin n) := tr w p (two x y) (.eq 0 1)
def memAt (w : Site n) (p x y : Fin n) := tr w p (two x y) (.mem 0 1)
def active (w : Site n) (p x y : Fin n) := Certificate.activeF p x y w.carrier w.order

def children (w : Site n) (q x y : Fin n) :=
  HF.Formula.all (.imp (active (w.map Fin.succ) q.succ 0 x.succ)
    (memAt (w.map Fin.succ) q.succ 0 y.succ))

/-- Every active child on the left is forced to belong to the right
at the same stronger condition. -/
def included (w : Site n) (p x y : Fin n) :=
  HF.Formula.all (.imp (valid (w.map Fin.succ) 0)
    (.imp (edge (w.map Fin.succ) 0 p.succ) (children (w.map Fin.succ) 0 x.succ y.succ)))

def bothSides (w : Site n) (p x y : Fin n) :=
  andF (included w p x y) (included w p y x)

def equation (w : Site n) (p x y : Fin n) :=
  (valid w p).imp (andF ((eqAt w p x y).imp (bothSides w p x y))
    ((bothSides w p x y).imp (eqAt w p x y)))

theorem renEq (f : Fin n → Fin m) (w : Site n) (p x y : Fin n) :
    rename f (eqAt w p x y) = eqAt (w.map f) (f p) (f x) (f y) := by
  rw [eqAt,tr,Line.Ground.renameTranslate,SetArithmetic.two_map]; rfl

theorem renMem (f : Fin n → Fin m) (w : Site n) (p x y : Fin n) :
    rename f (memAt w p x y) = memAt (w.map f) (f p) (f x) (f y) := by
  rw [memAt,tr,Line.Ground.renameTranslate,SetArithmetic.two_map]; rfl

theorem renChildren (f : Fin n → Fin m) (w : Site n) (q x y : Fin n) :
    rename f (children w q x y) = children (w.map f) (f q) (f x) (f y) := by
  rw [children,rename,rename,renMem]; rfl

theorem renIncl (f : Fin n → Fin m) (w : Site n) (p x y : Fin n) :
    rename f (included w p x y) = included (w.map f) (f p) (f x) (f y) := by
  rw [included,rename,rename,rename,renChildren]; rfl

theorem renEquation (f : Fin n → Fin m) (w : Site n) (p x y : Fin n) :
    rename f (equation w p x y) = equation (w.map f) (f p) (f x) (f y) := by
  simp only [equation,bothSides,Line.rename_and,rename,renIncl,renEq]
  rfl

theorem carryEq (i : Force.extend f Γ Δ) (h : Pf Γ (eqAt w p x y) d) :
    Pf Δ (eqAt (w.map f) (f p) (f x) (f y)) d := by
  rw [← renEq]; exact carry i h

theorem carryIncl (i : Force.extend f Γ Δ) (h : Pf Γ (included w p x y) d) :
    Pf Δ (included (w.map f) (f p) (f x) (f y)) d := by
  rw [← renIncl]; exact carry i h

theorem carryActive (i : Force.extend f Γ Δ) (h : Pf Γ (active w p x y) d) :
    Pf Δ (active (w.map f) (f p) (f x) (f y)) d := carry i h

def Expansion (Γ : List (HF.Formula n)) (w : Site n) : Prop :=
  ∀ {m : Nat} {Δ : List (HF.Formula m)} {f : Fin n → Fin m}, Force.extend f Γ Δ →
    ∀ p x y, Pf Δ (equation (w.map f) p x y) (2^240)

theorem Expansion.map (h : Expansion Γ w) (i : Force.extend f Γ Δ) : Expansion Δ (w.map f) :=
  fun j => h (comp i j)

end EqLogic
open EqLogic

/-- Only the equation at slots 0, 2, 3 is needed in the original context. -/
def EqLaw (Ω : List (HF.Formula 1)) : Prop :=
  Pf (context Ω) (equation site 0 2 3) (2^240)

theorem EqLaw.expand {Ω : List (HF.Formula 1)} (h : EqLaw Ω) :
    Expansion (context Ω) site := by
  intro m Δ f i p x y
  have j : Force.extend (f ∘ old) (Prepare.site :: raised Ω) Δ :=
    comp (fun _ hu => List.mem_map_of_mem hu) i
  have t := carry (extension j p p x y) h
  rw [renEquation] at t
  exact t

end Q5Bounds.Frontend.SetProof.Atoms
end
