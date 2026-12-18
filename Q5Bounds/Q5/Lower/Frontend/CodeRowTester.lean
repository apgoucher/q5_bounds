import Q5Bounds.Q5.Lower.Frontend.CodeRowTransferReport

/-! # Reusable access to an arbitrarily large comparison test -/
noncomputable section
namespace Q5Bounds.Frontend.SetProof.Row.Rejection.Probe
open Q5Bounds.Q5.Lower
open LaverWA0 VonNeumannArithmetic
open CodeInduction
open Source.Forcing.Arithmetic.Test.Definable (pairAt reach)
open SetArithmetic (rename)
open GraphKit (depth_rename)
open Strong (Pf ap get extra pad carry)
open MatrixEval.RejectPath
open private Line.rename_number Line.rename_comp
  from Q5Bounds.Q5.Lower.Frontend.CodeLineTheory

variable {n : Nat} {Γ : List (HF.Formula n)} {f : Fin 17 → Fin n} {z : Fin n}
    {p : MatrixEval.P} {d : Nat}

def FailureAt (p : MatrixEval.P) (Γ : List (HF.Formula n)) (f : Fin 17 → Fin n) (z : Fin n) (d : Nat) :=
  ∀ {m : Nat} {Δ : List (HF.Formula m)} {g : Fin n → Fin m},
    Force.extend g Γ Δ → ∀ L Z l D M,
    Bounded Δ L (g (f 12)) (g (f 11)) (g (f 6)) (g (f 5)) (g (f 4)) →
    LineData Δ (g (f 12)) (g (f 16)) (g (f 7)) (g (f 11)) (g (f 6)) (g (f 5)) (g (f 4)) →
    AddSeed.Pf Δ (.mem (g z) L) 0 →
    Pf Δ (bad p L Z (g (f 12)) l D M (g (f 11)) (g (f 6)) (g (f 5)) (g (f 4))) d

/-- The table code and the context in which it is supplied may both
be chosen after the caller has installed the test. -/
structure Tester (p : MatrixEval.P) (Γ : List (HF.Formula n)) (f : Fin 17 → Fin n) : Prop where
  run : ∀ {m : Nat} {Δ : List (HF.Formula m)} {g : Fin n → Fin m} {z : Fin m} {d : Nat},
    Force.extend g Γ Δ → AddSeed.Pf Δ (number z) 0 →
    FailureAt p Δ (g ∘ f) z d → Pf Δ .bot (d+4096)

theorem Tester.map {m : Nat} {Δ : List (HF.Formula m)} {g : Fin n → Fin m}
    (t : Tester p Γ f) (e : Force.extend g Γ Δ) : Tester p Δ (g ∘ f) :=
  ⟨fun h nz fail => t.run (Force.comp e h) nz fail⟩

theorem Tester.refute (t : Tester p Γ f) (nz : AddSeed.Pf Γ (number z) 0)
    (fail : FailureAt p Γ f z d) : Pf Γ .bot (d+4096) :=
  t.run (Force.sameContext Γ) nz fail

end Q5Bounds.Frontend.SetProof.Row.Rejection.Probe
end
