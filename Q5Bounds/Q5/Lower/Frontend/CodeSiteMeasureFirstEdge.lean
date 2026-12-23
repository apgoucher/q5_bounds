import Q5Bounds.Q5.Lower.Frontend.ForcingMeasureCardEdge

noncomputable section
namespace Q5Bounds.Frontend.SetProof.Measure.Seed.Support
open Q5Bounds.Q5.Lower
open LaverWA0 VonNeumannArithmetic
open GraphKit (depth depth_rename)
open Force (Pf T K Site valid tr checkAt pad get)
open Atoms.EqLogic (memAt)

variable {n d e h : Nat} {Γ : List (HF.Formula n)} {w : Site n}
  {p a b x y : Fin n}

open Prepared.Bearing
open SetArithmetic (rename)
open Pinned (targetSite)
variable {Ω : List (HF.Formula 1)} {α : Fin 19 → Fin n}

theorem firstEdgeAtHead {a b : Fin n} (ρ : Fin 7 → Fin n)
    (i : Force.extend α (HeadSite.expanded (setupTheory Ω)) Γ)
    (col : Atoms.Equation.Instances Ω)
    (v : Pf Γ (valid (targetSite α) p) T)
    (m : Pf Γ (.mem a b) 1024)
    (k : Pf Γ (checkAt (ρ 1) a) e) (l : Pf Γ (checkAt (ρ 2) b) h) :
    Pf Γ (tr (targetSite α) p ρ (.mem 1 2)) (max (T+1313) (max e h)+12) := by
  have c := (Order.Compose.Joint.Ordinals.headClosed (setupTheory Ω)).map i
  have eqs := (orderInputs Ω).equality
  have E : Order.EqEnv Γ := ⟨c _ eqs.refl,c _ eqs.symm,c _ eqs.trans,c _ eqs.mem⟩
  have pair : Order.pairLaw n ∈ Γ := c _ (inputPairing _)
  have seed : closedAtInput NumberSetup.seed ∈ setupTheory Ω :=
    inductionKept (.tail _ (numberSeed _))
  have zero : Pf Γ (ex (empty 0)) 512 := Decide.NumberCases.obtainZero (get (c _ seed))
  have ax : closedAtInput Decide.CheckUnique.ax ∈ setupTheory Ω :=
    inductionKept (.tail _ (numbersKept List.mem_cons_self))
  have uq : Decide.CheckUnique.Small Γ :=
    Decide.CheckUnique.derive E (c _ (setupExt Ω)) (c _ ax)
  exact Force.pad (cardEdge ρ (Pinned.siteAt i (setupSite col)) E pair zero uq v m k l)
    (by unfold T; omega)

end Q5Bounds.Frontend.SetProof.Measure.Seed.Support
end
