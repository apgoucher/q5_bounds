import Q5Bounds.Q5.Lower.Frontend.CodeTotalLevels
import Q5Bounds.Q5.Lower.Frontend.CodeFamilyBounds

/-! # Taking the totality step below the high level and at the top -/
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
open Order.Compose (memOfIn mono trans ordOfReg)

/-- Only the middle stages require the induction hypothesis. At the
top we apply the same step once more to the complete initial segment. -/
structure Stage (Γ : List (HF.Formula n)) (b M α : Fin n) : Prop where
  high : CheckRank.Frame Γ b M
  layer : Layer Γ α
  smaller : ∀ {m} {Δ : List (HF.Formula m)} {f : Fin n → Fin m},
    Force.extend f Γ Δ → ∀ ν, Pf Δ (.mem ν (f α)) 24 → Pf Δ (.mem ν (f b)) 128
  inside : ∀ {m} {Δ : List (HF.Formula m)} {f : Fin n → Fin m},
    Force.extend f Γ Δ → ∀ x, Pf Δ (inLevelF x (f α)) (2^232) → Pf Δ (.mem x (f M)) (2^233)

theorem Stage.map (s : Stage Γ b M α) (i : Force.extend f Γ Δ) :
    Stage Δ (f b) (f M) (f α) := by
  refine ⟨s.high.map i,s.layer.map i,?_,?_⟩
  · intro l Θ g j
    exact s.smaller (comp i j)
  · intro l Θ g j
    have u := s.inside (comp i j)
    simp only [Function.comp_apply] at u
    exact u

theorem Stage.middle (h : CheckRank.Frame Γ b M) (p : Pf Γ (.mem α b) 24) :
    Stage Γ b M α := by
  refine ⟨h,h.below p,?_,?_⟩
  · intro m Δ f i ν v
    exact pad (trans (ordOfReg (h.map i).reg) (carry i p) v) (by decide)
  · intro m Δ f i x u
    have k := h.map i
    have o := ordOfReg k.reg
    have a := mono k.ground o k.layer.existsLevel (carry i p) u
    exact pad (memOfIn (k.ground.uniformAt o) k.lev a) (by decide)

theorem Stage.top (h : CheckRank.Frame Γ b M) : Stage Γ b M b := by
  refine ⟨h,h.layer,?_,?_⟩
  · intro m Δ f i ν v
    exact pad v (by decide)
  · intro m Δ f i x u
    have k := h.map i
    exact pad (memOfIn (k.ground.uniformAt (ordOfReg k.reg)) k.lev u) (by decide)

end Total
end Q5Bounds.Frontend.SetProof.Greatest.Permutation
end
