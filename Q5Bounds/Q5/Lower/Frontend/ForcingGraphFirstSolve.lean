import Q5Bounds.Q5.Lower.Frontend.ForcingGraphFirstFinal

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
theorem solve (o : Force.Preorder (world Ω) site) (s : Invariant (world Ω) site)
    (e : Force.extend f (world Ω) Γ)
    (hp : Pf Γ (HF.Formula.mem p (f 2)) 0)
    (mem : Pf Γ (Atoms.EqLogic.memAt (site.map f) p x (f 0)) 0) (R X : Fin n) :
    Pf Γ (tr p (f 2) (f 3) (three R X x) instanceF) (margin+300+10+10+10) := by
  unfold instanceF
  apply introAt _ (by decide +kernel)
  intro m Δ g i q hq qp hx
  apply introAt _ (by decide +kernel)
  intro a Λ h j r hr rq rule
  change Pf Λ (tr r _ _ _ (.imp denial .bot)) _
  apply introAt _ (by decide +kernel)
  intro b Θ k l u hu ur fail
  have ji := comp i j
  have w := comp ji l
  have d := comp e w
  have hh := carryAt (comp j l) hx
  have ht := carryAt l rule
  simp only [SetArithmetic.three_map] at hh ht fail
  have hp' := carry w hp
  have hq' := carry (comp j l) hq
  have qp' := carry (comp j l) qp
  have hr' := carry l hr
  have rq' := carry l rq
  have mem' := Foundation.carryMem w mem
  exact notPossible (p:=k (h (g p))) (q:=k (h q)) (r:=k r) (u:=u)
    (z:=k (h (g R))) (y:=k (h (g X))) (x:=k (h (g x))) o s d
    hp' hq' qp' hr' rq' hu ur mem' hh ht fail

end Q5Bounds.Frontend.SetProof.GraphCollect.Assemble.Gap.Early.Index.DC.First
end

