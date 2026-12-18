import Q5Bounds.Q5.Lower.Frontend.CodeTotalInterface
import Q5Bounds.Q5.Lower.Frontend.CodeGroundList

/-! # The common induction predicate for both actions -/
noncomputable section
namespace Q5Bounds.Frontend.SetProof.Greatest.Permutation
open Q5Bounds.Q5.Lower
open LaverWA0 VonNeumannArithmetic
open CodeInduction
open Force (Pf K get ap pad carry comp)
open SetArithmetic (rename two three)
open GraphKit (depth depth_and depth_ex depth_rename)
open Order.Compose (iffF)
open private Line.rename_and Line.rename_ex Line.rename_comp
  from Q5Bounds.Q5.Lower.Frontend.CodeLineTheory

variable {n m d e : Nat} {Γ : List (HF.Formula n)} {Δ : List (HF.Formula m)}
    {f : Fin n → Fin m} {G T M x y z v w u a b p q : Fin n} {t : Target}
    {P Q R : HF.Formula n}
open Q5Bounds.Frontend.SetProof.Order (EqEnv extra)

namespace Total
open GraphKit.Orders (inLevelF dep_in)
open Order.Compose (Goal done Hit renIn)
open Order.Compose.Rank (Layer)
open Decide
variable {ν α β : Fin n}
open Line.Ground (inductionF progressiveF beforeF)
open Q5Bounds.Theory (ordinalFormula)

def atLevel (G α : Fin n) : HF.Formula n :=
  .all ((inLevelF 0 α.succ).imp (value G.succ α.succ 0))

def stepAt (G b α : Fin n) : HF.Formula n := (HF.Formula.mem α b).imp (atLevel G α)

def previous (G b α : Fin n) : HF.Formula n :=
  .all ((HF.Formula.mem 0 α.succ).imp (stepAt G.succ b.succ 0))

def allLevels (G b : Fin n) : HF.Formula n := .all (stepAt G.succ b.succ 0)

def test : HF.Formula 3 := stepAt 1 2 0

theorem atSize (G α : Fin n) : depth (atLevel G α) ≤ 72 := by
  have := dep_in (0 : Fin (n+1)) α.succ
  have := valueSize G.succ α.succ 0
  simp only [atLevel,depth]; omega

theorem stepSize (G b α : Fin n) : depth (stepAt G b α) ≤ 73 := by
  have := atSize G α
  simp only [stepAt,depth]; omega

theorem prevSize (G b α : Fin n) : depth (previous G b α) ≤ 75 := by
  have := stepSize G.succ b.succ 0
  simp only [previous,depth]; omega

theorem allSize (G b : Fin n) : depth (allLevels G b) ≤ 74 := by
  have := stepSize G.succ b.succ 0
  simp only [allLevels,depth]; omega

theorem testSmall : depth test ≤ 73 := stepSize ..

theorem renAt (f : Fin n → Fin m) :
    rename f (atLevel G α) = atLevel (f G) (f α) := by
  rw [atLevel,rename,rename,renIn,renValue]; rfl

theorem renStepAt (f : Fin n → Fin m) :
    rename f (stepAt G b α) = stepAt (f G) (f b) (f α) := by
  rw [stepAt,rename,rename,renAt]; rfl

theorem renPrev (f : Fin n → Fin m) :
    rename f (previous G b α) = previous (f G) (f b) (f α) := by
  rw [previous,rename,rename,rename,renStepAt]; rfl

theorem renAll (f : Fin n → Fin m) :
    rename f (allLevels G b) = allLevels (f G) (f b) := by
  rw [allLevels,rename,renStepAt]; rfl

theorem useAt (h : Hit Γ (atLevel G α) d) (l : Pf Γ (inLevelF x α) e) :
    Pf Γ (value G α x) (max (d+2) e + 1) := by
  have u := h.atSlot x
  rw [rename,renIn,renValue] at u
  exact (u.ap l).pf

theorem useAll (a : Pf Γ (allLevels G b) 0) : Below Γ G b := by
  intro m Δ f i β x e l
  have k := carry i a
  rw [renAll] at k
  have u := (Hit.mk k ((allSize ..).trans (by decide))).atSlot β
  rw [renStepAt] at u
  exact pad (useAt (u.ap e) l) (by decide)

theorem usePrev (a : Pf Γ (previous G b α) 0) (k : Layer Γ α)
    (high : CheckRank.Frame Γ b M) (u : Pf Γ (.mem ν α) 24) (v : Pf Γ (.mem ν b) 24) :
    Below Γ G ν := by
  intro m Δ f i β x e l
  have p := carry i a
  rw [renPrev] at p
  have h := (Hit.mk p ((prevSize ..).trans (by decide))).atSlot β
  rw [rename,rename,renStepAt] at h
  have r := Order.Compose.trans (k.map i).ordinal (carry i u) e
  have s := Order.Compose.trans (Order.Compose.ordOfReg (high.map i).reg) (carry i v) e
  exact pad (useAt ((h.ap r).ap s) l) (by decide)

theorem topPrior (a : Pf Γ (allLevels G b) 0) :
    Pf Γ (previous G b b) 12 := by
  have k := (Hit.mk a ((allSize ..).trans (by decide))).fresh
  have v := k.under (.mem 0 b.succ)
  exact pad ((done v.pf).imp.all ((prevSize ..).trans (by decide))) (by decide)

def inductRule : GroundRules.Rule := GroundRules.Rule.induct test (by decide)
  (testSmall.trans (by decide))

theorem inductAt (law : Order.closed n inductRule.sentence ∈ Γ)
    (p : Pf Γ (.all ((previous G.succ b.succ 0).imp (stepAt G.succ b.succ 0))) d) :
    Pf Γ (allLevels G b) (max 4 d+1) := by
  have r := Foundation.reopenAt (p:=inductionF test) (two G b)
    (by rw [Line.Ground.depth_induction]; have := testSmall; omega) law
  simp only [inductionF,progressiveF,beforeF,test,rename,renStepAt] at r
  exact ap r p

end Total
end Q5Bounds.Frontend.SetProof.Greatest.Permutation
end
