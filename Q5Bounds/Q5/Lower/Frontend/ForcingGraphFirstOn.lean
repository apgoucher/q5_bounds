import Q5Bounds.Q5.Lower.Frontend.ForcingGraphFirstSolve
import Q5Bounds.Q5.Lower.Frontend.ForcingGraphFirstRename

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
private theorem universal {p x C D : Fin n}
    (body : ∀ {m} {Δ : List (HF.Formula m)} {f : Fin n → Fin m}, Force.extend f Γ Δ →
      ∀ R X, Pf Δ (tr (f p) (f C) (f D) (three R X (f x)) instanceF) (margin+330)) :
    Pf Γ (dcAt C D p x) (margin+330+4+4) := by
  unfold dcAt
  apply introEvery (by decide +kernel)
  intro m Δ g i X
  apply introEvery (by decide +kernel)
  intro a Λ h j R
  have z : Fin.cases R (h ∘ Fin.cases X (g ∘ fun _ : Fin 1 => x)) =
      three R (h X) (h (g x)) :=
    funext (Fin.cases rfl (Fin.cases rfl (Fin.cases rfl fun i => i.elim0)))
  rw [z]
  exact body (comp i j) R (h X)

theorem onMember (o : Force.Preorder (world Ω) site) (s : Invariant (world Ω) site)
    (e : Force.extend f (world Ω) Γ)
    (hp : Pf Γ (HF.Formula.mem p (f 2)) 0)
    (mem : Pf Γ (Atoms.EqLogic.memAt (site.map f) p x (f 0)) 0) :
    Pf Γ (dcAt (f 2) (f 3) p x) (margin+330+4+4) := by
  apply universal
  intro m Δ g i R X
  have a := carry i hp
  have b := Foundation.carryMem i mem
  exact solve (f:=g ∘ f) (p:=g p) (x:=g x) o s (comp e i) a b R X

theorem reindex {j : Nat} (φ : HF.Formula r) (f : Fin r → Fin j)
    (p C D : Fin n) (σ : Fin j → Fin n) :
    tr p C D σ (rename f φ) = tr p C D (σ ∘ f) φ := by
  unfold tr
  induction φ generalizing n j with
  | bot => rfl
  | eq | mem => rfl
  | imp φ ψ ih jh =>
    rw [rename,Atomic.translate,Atomic.translate,ih,jh]
    rfl
  | all φ ih =>
    rw [rename,Atomic.translate,Atomic.translate,ih]
    congr 2
    exact funext (Fin.cases rfl fun _ => rfl)

end Q5Bounds.Frontend.SetProof.GraphCollect.Assemble.Gap.Early.Index.DC.First
end

