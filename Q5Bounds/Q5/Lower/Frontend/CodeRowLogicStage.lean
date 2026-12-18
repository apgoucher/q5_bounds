import Q5Bounds.Q5.Lower.Frontend.CodeRowFlagReadRegister
import Q5Bounds.Q5.Lower.Frontend.CodeRowLogicRefute
import Q5Bounds.Q5.Lower.Frontend.CodeRowReportBounds

/-! # Registers of the logical axiom test

The scanner first loads the shape. Opening the two header fields
installs the context in register 9 and the conclusion in register 10.
The annotation and selector tests share this register assignment.
-/
noncomputable section
namespace Q5Bounds.Frontend.SetProof.Row.Rejection.Probe.Logic
open Q5Bounds.Q5.Lower
open LaverWA0 VonNeumannArithmetic
open CodeInduction
open Source.Forcing.Arithmetic.Test (numeralF)
open MatrixEval (P E)
open MatrixEval.RejectPath (badLogic Pattern annotationCheck)
open MP.Witness.Reach (Base)
open Strong (Pf get extra carry pad)
open Trail (Fits Stage)
open Trail.Loaded (loaded)
open SetArithmetic (rename)
open GraphKit (depth depth_and)
variable {n : Nat} {Γ : List (HF.Formula n)} {f : Fin 17 → Fin n}
  {L Z l D M c : Fin n} {j : Nat}

def stage := (loaded.push 9).push 10

def slots (f : Fin 17 → Fin n) (L Z l D M c : Fin n) : Fin 12 → Fin n :=
  Fin.cases (f 10) (Fin.cases c (pack (f 4) (f 5) (f 6) (f 11) M D l L Z (f 12)))

theorem read7 (f : Fin 17 → Fin n) (L Z l D M c : Fin n) :
    Flag.Read.Reg stage.slots (slots f L Z l D M c) stage.reg 7 (f 5) :=
  ⟨.there (.there (.there .here)),rfl,rfl⟩

theorem read8 (f : Fin 17 → Fin n) (L Z l D M c : Fin n) :
    Flag.Read.Reg stage.slots (slots f L Z l D M c) stage.reg 8 (f 4) :=
  ⟨.there (.there .here),rfl,rfl⟩

theorem read9 (f : Fin 17 → Fin n) (L Z l D M c : Fin n) :
    Flag.Read.Reg stage.slots (slots f L Z l D M c) stage.reg 9 c :=
  ⟨.there .here,rfl,rfl⟩

theorem read10 (f : Fin 17 → Fin n) (L Z l D M c : Fin n) :
    Flag.Read.Reg stage.slots (slots f L Z l D M c) stage.reg 10 (f 10) :=
  ⟨.here,rfl,rfl⟩

theorem limit (f : Fin 17 → Fin n) (L Z l D M c : Fin n) :
    stage.Limit (slots f L Z l D M c) L :=
  ((((((Trail.onPath L Z (f 12) l D M).push (f 11) 5).push (f 6) 6).push (f 5) 7).push
    (f 4) 8).push c 9).push (f 10) 10

def Case (Γ : List (HF.Formula n)) (f : Fin 17 → Fin n) (d : Nat) :=
  ∀ {m : Nat} {Δ : List (HF.Formula m)} {g : Fin n → Fin m}, Force.extend g Γ Δ →
    ∀ L Z l D M c, AddSeed.Pf Δ (number L) 0 → Parts Δ c (g (f 10)) (g (f 6)) →
    Bounded Δ L (g (f 12)) (g (f 11)) (g (f 6)) (g (f 5)) (g (f 4)) →
    Pf Δ (stage.view (slots (g ∘ f) L Z l D M c) (Pattern.select Pattern.logical 27)) 0 →
    Pf Δ (stage.view (slots (g ∘ f) L Z l D M c) annotationCheck) 0 →
    depth (stage.view (slots (g ∘ f) L Z l D M c) (Pattern.select Pattern.logical 27)) ≤ 2^245 →
    depth (stage.view (slots (g ∘ f) L Z l D M c) annotationCheck) ≤ 2^245 →
    Pf Δ .bot d

end Q5Bounds.Frontend.SetProof.Row.Rejection.Probe.Logic
end
