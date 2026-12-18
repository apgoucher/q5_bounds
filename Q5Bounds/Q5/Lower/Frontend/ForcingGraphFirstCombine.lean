import Q5Bounds.Q5.Lower.Frontend.ForcingGraphFirstRules

/-! # Constructing the forced conjunction at the last challenge -/
noncomputable section
namespace Q5Bounds.Frontend.SetProof.GraphCollect.Assemble.Gap.Early.Index.DC.First
open Q5Bounds.Q5 Q5Bounds.Q5.Lower
open LaverWA0 VonNeumannArithmetic
open CodeInduction CodeInduction.ForcedFinish
open Source.Forcing Source.Forcing.Realize
open Q5Bounds.Choice.SetForcing
open SetArithmetic (rename two three)
open Force (K Pf get pad ap carry comp)
open GraphKit (depth depth_rename depth_and depth_ex)
open Hierarchy.FirstHead (renameAtomic fits room)
open private Line.rename_comp Line.rename_and Line.rename_ex
  from Q5Bounds.Q5.Lower.Frontend.CodeLineTheory
open private Line.Ground.renameEntry from Q5Bounds.Q5.Lower.Frontend.CodeForceMP

variable {n m r d e : Nat} {Γ : List (HF.Formula n)} {Δ : List (HF.Formula m)}
  {C D p q u : Fin n} {a b : HF.Formula r} {σ : Fin r → Fin n}

theorem both (l : Chain Γ C D) (ga : Guarded a) (gb : Guarded b)
    (small : depth (andF a b) ≤ 140) (hp : Pf Γ (.mem p C) 0)
    (ha : Pf Γ (tr p C D σ a) d) (hb : Pf Γ (tr p C D σ b) e) :
    Pf Γ (tr p C D σ (andF a b)) (max (max d e) cost+1500+10) := by
  change depth (.imp (.imp a (.imp b .bot)) .bot) ≤ 140 at small
  change Pf Γ (tr p C D σ (.imp (.imp a (.imp b .bot)) .bot)) _
  apply introAt _ small
  intro m Δ f i q hq qp deny
  simp only [depth] at small
  have xa := down (l.map i) ga (by omega) (carry i hp) hq qp (carryAt i ha)
  have xb := down (l.map i) gb (by omega) (carry i hp) hq qp (carryAt i hb)
  have qq := l.refl i hq
  have denyB := applyAt (by simp only [depth]; omega) deny hq qq xa
  exact pad (applyAt (by simp only [depth]; omega) denyB hq qq xb) (by omega)

theorem refused (l : Chain Γ C D) (ga : Guarded a) (small : depth a ≤ 130)
    (hp : Pf Γ (.mem p C) 0) (h : Pf Γ (tr p C D σ a) d) :
    Pf Γ (tr p C D σ (.imp (.imp a .bot) .bot)) (max d cost + 1500+10) := by
  apply introAt _ (by simp only [depth]; omega)
  intro m Δ f i q hq qp deny
  have t := down (l.map i) ga (by omega) (carry i hp) hq qp (carryAt i h)
  exact pad (applyAt (by simp only [depth]; omega) deny hq (l.refl i hq) t)
    (by omega)

open Q5Bounds.Choice (solution dcFormula)
open private Q5Bounds.Choice.total from Q5Bounds.Choice.Dependent

def previous : HF.Formula 3 :=
  .all (.imp (.mem 0 3) (rename (fun _ => 0) dcFormula))

def nonemptyF : HF.Formula 3 := ex (.mem 0 2)

def denial : HF.Formula 3 :=
  match solution with
  | .imp a _ => a
  | _ => .bot

theorem introduced (l : Chain Γ C D) (hp : Pf Γ (.mem p C) 0)
    {τ : Fin 3 → Fin n} (early : Pf Γ (tr p C D τ previous) cost)
    (hx : Pf Γ (tr p C D τ nonemptyF) (cost+3000))
    (rule : Pf Γ (tr p C D τ Q5Bounds.Choice.total) (cost+3000))
    (fail : Pf Γ (tr p C D τ denial) 0) :
    Pf Γ (tr p C D τ Critical.failure) (cost+8000) := by
  have nf : Pf Γ (tr p C D τ (.imp solution .bot)) (max 0 cost+1500+10) :=
    refused l (.every .arrow) (by decide +kernel) hp fail
  have a := both l (.every .arrow) .arrow (by decide +kernel) hp rule nf
  have b := both l .arrow .arrow (by decide +kernel) hp hx a
  exact pad (both l (.every .arrow) .arrow (by decide +kernel) hp early b) (by decide)

end Q5Bounds.Frontend.SetProof.GraphCollect.Assemble.Gap.Early.Index.DC.First
end

