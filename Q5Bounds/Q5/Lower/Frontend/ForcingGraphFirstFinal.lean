import Q5Bounds.Q5.Lower.Frontend.ForcingGraphFirstDense

/-! # Forced choice on every member of the checked ordinal -/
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

open Q5Bounds.Choice (dcFormula)
open private Q5Bounds.Choice.total from Q5Bounds.Choice.Dependent
open Force (Site)
open Hierarchy.FirstHead (locate)
variable {Ω : List (HF.Formula 0)} {x y z : Fin n} {f : Fin 5 → Fin n}
abbrev site : Site 5 := ⟨2,3,0⟩

theorem finalCheck (o : Force.Preorder (world Ω) site) (s : Invariant (world Ω) site)
    (e : Force.extend f (world Ω) Γ) (hu : Pf Γ (.mem u (f 2)) 512)
    (up : Pf Γ (entry (f 3) u p) (2^239))
    (mem : Pf Γ (Atoms.EqLogic.memAt (site.map f) p x (f 0)) 0)
    (a₁ : Pf Γ (tr u (f 2) (f 3) (three z y x) nonemptyF) (2^240))
    (a₂ : Pf Γ (tr u (f 2) (f 3) (three z y x) Q5Bounds.Choice.total) (2^240))
    (fail : Pf Γ (tr u (f 2) (f 3) (three z y x) denial) 0) :
    Pf Γ .bot (margin+300) := by
  refine pad (Foundation.witness (w:=site.map f) (q:=u) (k:=margin+100) mem
    (pad hu (by decide)) up ?_) (by decide)
  intro c Ψ b w v Y hv vu act eq
  have d := comp e w
  have dc := s d v (b x) Y hv eq (childAt d hv act)
  have h₁ := carryAt w a₁
  have h₂ := carryAt w a₂
  have h₃ := carryAt w fail
  rw [SetArithmetic.three_map] at h₁ h₂ h₃
  exact reject (o.map d) (carry w hu) hv vu h₁ h₂ h₃ dc

theorem notPossible {r : Fin n} (o : Force.Preorder (world Ω) site) (s : Invariant (world Ω) site)
    (e : Force.extend f (world Ω) Γ)
    (hp : Pf Γ (.mem p (f 2)) 0)
    (hq : Pf Γ (.mem q (f 2)) 0) (qp : Pf Γ (entry (f 3) q p) 0)
    (hr : Pf Γ (.mem r (f 2)) 0) (rq : Pf Γ (entry (f 3) r q) 0)
    (hu : Pf Γ (.mem u (f 2)) 0) (ur : Pf Γ (entry (f 3) u r) 0)
    (mem : Pf Γ (Atoms.EqLogic.memAt (site.map f) p x (f 0)) 0)
    (hx : Pf Γ (tr q (f 2) (f 3) (three z y x) nonemptyF) 0)
    (rule : Pf Γ (tr r (f 2) (f 3) (three z y x) Q5Bounds.Choice.total) 0)
    (fail : Pf Γ (tr u (f 2) (f 3) (three z y x) denial) 0) :
    Pf Γ .bot (margin+300) := by
  have o' := o.map e
  have hp' := pad hp (show 0 ≤ 512 by decide)
  have hq' := pad hq (show 0 ≤ 512 by decide)
  have hr' := pad hr (show 0 ≤ 512 by decide)
  have hu' := pad hu (show 0 ≤ 512 by decide)
  have uq := chainJoin o' hq' hr' hu' ur rq
  have up := chainJoin o' hp' hq' hu' uq qp
  have a₁ := descend (a:=nonemptyF) o' .arrow (by decide +kernel) hq' hu'
    (pad uq (by decide)) hx
  have a₂ := descend (a:=Q5Bounds.Choice.total) o' (.every .arrow) (by decide +kernel)
    hr' hu' (pad ur (by decide)) rule
  exact finalCheck o s e hu' (pad up (by decide)) mem
    (pad a₁ (by decide +kernel)) (pad a₂ (by decide +kernel)) fail

end Q5Bounds.Frontend.SetProof.GraphCollect.Assemble.Gap.Early.Index.DC.First
end

