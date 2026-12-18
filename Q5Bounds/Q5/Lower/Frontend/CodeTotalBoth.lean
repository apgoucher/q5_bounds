import Q5Bounds.Q5.Lower.Frontend.CodeTotalInduct
import Q5Bounds.Q5.Lower.Frontend.CodeTotalRow
import Q5Bounds.Q5.Lower.Frontend.CodeTotalName

/-! # Preserving the high level for both actions -/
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
variable {H F S : Fin n}

def rule (t : Target) : GroundRules.Rule :=
  GroundRules.Rule.separate (imagePredicate t) (by decide) (imageDepth t)

def rules := [inductRule, rule .condition, rule .name]

def conclusion (F H b : Fin n) := andF (atLevel F b) (atLevel H b)

theorem conclusionSmall (F H b : Fin n) : depth (conclusion F H b) ≤ 80 := by
  have := atSize F b
  have := atSize H b
  rw [conclusion,depth_and]
  omega

theorem carryConclusion (i : Force.extend f Γ Δ) (h : Pf Γ (conclusion F H b) d) :
    Pf Δ (conclusion (f F) (f H) (f b)) d := by
  have u := carry i h
  rw [conclusion,Line.rename_and,renAt,renAt] at u
  exact u

private theorem applyName (a : CheckRank.Frame Γ b M) (p : Pf Γ (Reverse.pairClosure M) 0)
    (pair : Order.pairLaw n ∈ Γ) (h : Pf Γ (graph .name H M F) 0)
    (paid : GroundRules.Ready Γ rules) (prev : Pf Γ (previous F b b) 0) :
    Pf Γ (atLevel H b) (2^234+69) := by
  have k : Inputs Γ .name b M H F := by
    refine ⟨a,h,p,pair,paid (rule .name) (.tail _ (.tail _ (.head _))),?_⟩
    intro m Δ f i ν nb r v l
    have g := carry i prev
    rw [renPrev] at g
    have u := a.map i
    exact name u nb (Graph.carryPair i pair) r (usePrev g u.layer u nb nb) l
  exact k.top (paid inductRule (.head _))

/-- Cut the whole first induction into the second. Singleton labels
can request an image at any smaller level, even on a malformed name. -/
private theorem combine (a : CheckRank.Frame Γ b M) (p : Pf Γ (Reverse.pairClosure M) 0)
    (pair : Order.pairLaw n ∈ Γ) (sw : Swaps Γ S)
    (c : Pf Γ (graph .condition F M S) 0) (h : Pf Γ (graph .name H M F) 0)
    (paid : GroundRules.Ready Γ rules) : Pf Γ (conclusion F H b) (2^234+99) := by
  have k : Inputs Γ .condition b M F S := by
    refine ⟨a,c,p,pair,paid (rule .condition) (.tail _ (.head _)),?_⟩
    intro m Δ f i ν nb r v l
    exact condition (a.map i) nb (Graph.carryPair i pair) (sw.map i) r l
  let X := allLevels F b
  let P := previous F b b
  have i := Force.addContext Γ X
  have j := Force.addContext (X :: Γ) P
  have z := comp i j
  have prior : Pf (P :: X :: Γ) (previous F b b) 0 := get List.mem_cons_self
  have first := (k.map z).atStage (Stage.top (a.map z)) prior
  have second := applyName (a.map z) (extra P (extra X p)) (.tail _ (.tail _ pair))
    (extra P (extra X h)) (paid.map z) prior
  have dep := conclusionSmall F H b
  have r : Pf (P :: X :: Γ) (conclusion F H b) (2^234+93) :=
    (done first).leftRight (done second) (dep.trans (by decide))
  have prev := topPrior (get (Γ:=X :: Γ) (u:=allLevels F b) List.mem_cons_self)
  have u := cite prev ((prevSize ..).trans (by decide)) (dep.trans (by decide)) r
  exact cite (k.induction (paid inductRule (.head _))) ((allSize ..).trans (by decide))
    (dep.trans (by decide)) u

theorem both (a : CheckRank.Frame Γ b M) (pair : Order.pairLaw n ∈ Γ)
    (e : Pf Γ (ex (empty 0)) 512) (sw : Swaps Γ S)
    (c : Pf Γ (graph .condition F M S) 0) (h : Pf Γ (graph .name H M F) 0)
    (paid : GroundRules.Ready Γ rules) : Pf Γ (conclusion F H b) (2^234+102) := by
  let P := Reverse.pairClosure M
  have i := Force.addContext Γ P
  have d := combine (a.map i) (get List.mem_cons_self) (.tail _ pair) (sw.map i)
    (extra P c) (extra P h) (paid.map i)
  exact cite (Reverse.pairClosureOf a pair e) (of_decide_eq_true rfl)
    ((conclusionSmall ..).trans (by decide)) d

end Total
end Q5Bounds.Frontend.SetProof.Greatest.Permutation
end
