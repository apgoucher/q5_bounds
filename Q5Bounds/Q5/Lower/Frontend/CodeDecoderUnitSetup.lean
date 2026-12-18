import Q5Bounds.Q5.Lower.Frontend.CodeDecoderUnit

/-! # Obtaining the parser arithmetic premises at ground setup

Adjoin three fixed Separation instances, including the one for the
pair decomposition, and the two fixed set laws for updating graphs.
Setup supplies the remaining equality, pairing, extensionality and
number seed axioms. The arbitrary inner theory still requires its
own copies of these laws. -/
noncomputable section
namespace Q5Bounds.Frontend.SetProof.DecoderArithmetic.Values
open Q5Bounds.Q5.Lower
open LaverWA0 VonNeumannArithmetic
open CodeInduction
open GraphKit (depth)
open AddSeed (Pf)

variable {Ω : List (HF.Formula 1)}

def extras (Ω : List (HF.Formula 1)) :=
  closedAtInput Unpair.separation ::
  closedAtInput (sep (pred symbols.add)) ::
  closedAtInput (sep (pred symbols.mul)) ::
  closedAtInput AddAdvance.noCycle ::
  closedAtInput AddAdvance.patchF :: Ω

theorem setupSeparationFor {F : HF.Formula 3} (s : depth F ≤ 200) (b : Background Ω) :
    Background (closedAtInput (sep (pred F)) :: Ω) := by
  have small : depth (test (pred F) (1 : Fin 5) 0) ≤ 1000 := by
    rw [testValue]
    exact (valueSize s _ _).trans (by decide)
  exact b.consClosed (p:=sep (pred F))
    (PathSeparate.sepAtSetup (n:=4) (test (pred F) (1 : Fin 5) 0) (by decide) small)
    (by decide) (by decide)

theorem provided (b : Background Ω) : Background (extras Ω) := by
  have a := b.consClosed (p:=AddAdvance.patchF)
    (Patch.update Patch.separation) (by decide) (by decide)
  have c := a.consClosed (p:=AddAdvance.noCycle)
    AddAdvance.Cycle.asymmetry (by decide) (by decide)
  exact (setupSeparationFor addSize (setupSeparationFor mulSize c)).unpairSeparation

theorem ofExtras {Λ : List (HF.Formula 1)} (i : ∀ u ∈ extras Ω, u ∈ Λ) :
    Data (setupTheory Λ) := by
  have a := (orderInputs Λ).equality
  have E : AddSeed.Env (setupTheory Λ) :=
    ⟨⟨a.refl,a.symm,a.trans,a.mem⟩,setupExt Λ,inputPairing _⟩
  have k {u : HF.Formula 1} (h : u ∈ extras Ω) : u ∈ setupTheory Λ := setupKept (i _ h)
  exact ⟨⟨E,k (.tail _ (.tail _ (.tail _ List.mem_cons_self))),
      k (.tail _ (.tail _ (.tail _ (.tail _ List.mem_cons_self))))⟩,
    inductionKept (.tail _ (numberSeed _)),k (.tail _ List.mem_cons_self),
    k (.tail _ (.tail _ List.mem_cons_self))⟩

theorem atSetup (Ω : List (HF.Formula 1)) :
    Data (setupTheory (extras Ω)) :=
  ofExtras (Ω:=Ω) (fun _ h => h)

theorem parseAtSetup (Ω : List (HF.Formula 1))
    (step : Pf (setupTheory (extras Ω)) (closedAtInput Unpair.nextF) (2^224))
    (common : D (Prepared.inputs (setupTheory (extras Ω))) (closedAtInput Path.common) (2^243))
    (cancel : D (Prepared.inputs (setupTheory (extras Ω))) (closedAtInput Path.cancel) (2^243)) :
    D (Prepared.inputs (setupTheory (extras Ω))) (Prepared.telescope 1 3 Prepared.parsed)
      Prepared.stageCost :=
  parseFromThree (atSetup Ω) (setupKept List.mem_cons_self) step common cancel

end Q5Bounds.Frontend.SetProof.DecoderArithmetic.Values
end
