import Q5Bounds.Q5.Lower.Frontend.ForcingGraphFirstOn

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

private theorem liftPrevious {φ : HF.Formula 1} (sm : depth φ ≤ 120)
    (body : ∀ {n : Nat} {Γ : List (HF.Formula n)} {f : Fin 5 → Fin n},
       Force.extend f (world Ω) Γ → ∀ q y, Pf Γ (.mem q (f 2)) 0 →
       Pf Γ (Atoms.EqLogic.memAt (site.map f) q y (f 0)) 0 →
       Pf Γ (tr q (f 2) (f 3) (fun _ => y) φ) (margin+338))
    (e : Force.extend f (world Ω) Γ) (p R X : Fin n) :
    Pf Γ (tr p (f 2) (f 3) (three R X (f 0))
      (.all (.imp (.mem 0 3) (rename (fun _ => 0) φ)))) cost := by
  refine pad (d:=margin+338+10+4) ?_ (by decide)
  apply introEvery (by simp only [depth,depth_rename]; omega)
  intro m Δ g i y
  apply introAt _ (by simp only [depth,depth_rename]; omega)
  intro a Λ h j q hq _ hy
  rw [reindex]
  have v := body (comp e (comp i j)) q (h y) hq hy
  exact v

theorem earlier (o : Force.Preorder (world Ω) site) (s : Invariant (world Ω) site) :
    Earlier (world Ω) 2 3 0 := by
  intro n Γ f e p R X _
  exact liftPrevious (φ:=dcFormula) (by decide +kernel)
    (fun i q y h hy => onMember (p:=q) (x:=y) o s i h hy) e p R X

theorem locateOfInvariant (a : FundedOrder) (paid : Grounded Ω)
    (o : Force.Preorder (world Ω) site) (s : Invariant (world Ω) site) :
    Stored.D tables (GraphKit.ambient locate positioned) ceiling :=
  locateOfEarlier a paid o (earlier o s)

/-- The same four atomic forcing laws used at the Foundation site now
give the entire localization deduction for unrestricted name quantifiers. -/
theorem locateOfData (a : FundedOrder) (paid : Grounded Ω)
    (o : Force.Preorder (world Ω) site) (s : Foundation.Data (world Ω) site) :
    Stored.D tables (GraphKit.ambient locate positioned) ceiling :=
  locateOfInvariant a paid o (invariant s)

end Q5Bounds.Frontend.SetProof.GraphCollect.Assemble.Gap.Early.Index.DC.First
end

