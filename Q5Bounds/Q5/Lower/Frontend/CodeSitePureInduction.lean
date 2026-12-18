import Q5Bounds.Q5.Lower.Frontend.CodeSitePureFoundation
import Q5Bounds.Q5.Lower.Frontend.CodeChainInput
import Q5Bounds.Q5.Lower.Frontend.CodeGroundList

/-! # One ground induction with four closed equality hypotheses -/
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
open Decide.CheckSeparation (describe takeTest useFilter carryDescription)
open private Line.rename_and Line.rename_ex Line.rename_comp
  from Q5Bounds.Q5.Lower.Frontend.CodeLineTheory
variable {n m d h : Nat} {Γ : List (HF.Formula n)} {Δ : List (HF.Formula m)}
  {w : Site n} {f : Fin n → Fin m} {Ω : List (HF.Formula 1)}
  {W κ L b M U x y c p : Fin n} {q : HF.Formula n}

open Prepared.Tag
open Prepared.Bearing.HeadSite (expanded)
open Measure.Pinned (targetSite)
open Force (Bundle tr)
open private Line.downF Line.powersF Line.commonF Line.omegaF
  from Q5Bounds.Q5.Lower.Frontend.CodeRegion

open Foundation (reopen rule renRule)
open Foundation.Chain (onNames box twice nameProof)
open Q5Bounds.Frontend.SetProof.Order (closed eqRefl eqSymm eqTrans eqMem EqEnv)
open Line.Ground (inductionF depth_induction)

namespace Regularity

private def w₀ : Site 5 := ⟨0,1,2⟩
private def σ₀ : Fin 2 → Fin 5 := two 3 4
private theorem bound : depth Core.avoids ≤ Foundation.F := by decide
private def φ := box (box (onNames w₀ σ₀ Core.avoids))

private theorem small : depth φ ≤ 2^251 := by
  apply twice
  exact (Foundation.claimDepth ((w₀.map Fin.succ).map Fin.succ) (Fin.succ (0 : Fin 6)) 0
    (Fin.succ ∘ Fin.succ ∘ σ₀) bound).trans (by decide)

def registration := GroundRules.Rule.induct φ (by decide) small

private def facts := [registration.sentence,eqRefl,eqSymm,eqTrans,eqMem]
private def fixed := facts.map (closed 5)

private theorem seed : Pf fixed (rule w₀ σ₀ Core.avoids) Foundation.D := by
  have eqs : EqEnv fixed := by
    refine ⟨?_,?_,?_,?_⟩
    all_goals apply List.mem_map_of_mem
    · exact .tail _ List.mem_cons_self
    · exact .tail _ (.tail _ List.mem_cons_self)
    · exact .tail _ (.tail _ (.tail _ List.mem_cons_self))
    · exact .tail _ (.tail _ (.tail _ (.tail _ List.mem_cons_self)))
  have h : closed 5 registration.sentence ∈ fixed := List.mem_map_of_mem List.mem_cons_self
  apply nameProof eqs bound
  refine reopen (p:=inductionF φ) ?_ (by decide) ?_
  · rw [depth_induction]
    exact (Nat.add_le_add_right small 5).trans (by decide)
  · have r := List.mem_map_of_mem (f:=rename Fin.succ) h
    rw [closed,Line.rename_comp,show Fin.succ ∘ (Fin.elim0 : Fin 0 → Fin 5) =
      Fin.elim0 from funext (fun j => j.elim0)] at r
    exact r

private def slots (s : Site n) (σ : Fin 2 → Fin n) : Fin 5 → Fin n :=
  Fin.cases s.carrier (Fin.cases s.order (Fin.cases s.names σ))

private theorem good (w : Site n) (σ : Fin 2 → Fin n) : slots w σ ∘ σ₀ = σ := by
  funext i
  refine Fin.cases ?_ (fun j => ?_) i
  · rfl
  · refine Fin.cases ?_ (fun k => k.elim0) j
    rfl

theorem instanceAt (eqs : EqEnv Γ) (reg : closed n registration.sentence ∈ Γ)
    (w : Site n) (σ : Fin 2 → Fin n) :
    Pf Γ (rule w σ Core.avoids) Foundation.D := by
  have s := seed.subst (slots w σ)
  rw [renRule,good] at s
  apply s.weaken
  intro u i
  obtain ⟨_,h,rfl⟩ := List.mem_map.mp i
  obtain ⟨p,z,rfl⟩ := List.mem_map.mp h
  rw [closed,Line.rename_comp,show slots w σ ∘ (Fin.elim0 : Fin 0 → Fin 5) = Fin.elim0
    from funext (fun j => j.elim0)]
  simp only [facts,List.mem_cons,List.not_mem_nil,or_false] at z
  rcases z with rfl|rfl|rfl|rfl|rfl
  · exact reg
  · exact eqs.r
  · exact eqs.s
  · exact eqs.t
  · exact eqs.m

end Regularity

end Q5Bounds.Frontend.SetProof.Search.Reflection.Operation.Forward.Joint.Lookup.Listing
end
