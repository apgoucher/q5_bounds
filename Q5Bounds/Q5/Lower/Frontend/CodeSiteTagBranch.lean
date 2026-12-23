import Q5Bounds.Q5.Lower.Frontend.CodeSiteTagReport
import Q5Bounds.Q5.Lower.Frontend.CodeSiteTagUnwrap
import Q5Bounds.Q5.Lower.Frontend.CodeRowReportSharedMP

/-! # The fixed and schematic cases of the theory test

The bound for testing a schema can depend on a counterexample.
The selected search limit need only exceed that bound. The equality
test for a fixed axiom is opened at the same limit as the schema test. -/
noncomputable section
namespace Q5Bounds.Frontend.SetProof.Prepared.Tag
open Q5Bounds.Q5.Lower
open LaverWA0 VonNeumannArithmetic
open CodeInduction Row.Rejection
open Source.Forcing.Arithmetic.Test (numeralF pairF)
open Source.Forcing.Arithmetic.Test.Definable (pairAt head)
open MatrixEval.RejectPath
open SetArithmetic (rename)
open GraphKit (depth depth_and)
open Strong (Pf pad carry get ap extra)
open Trail (Fits Stage)
open Probe.Logic (stage)
open Row.MP (sat)
open Row.MP.Witness.Mismatch (short)
open private Line.rename_number Line.rename_num from Q5Bounds.Q5.Lower.Frontend.CodeLineTheory
variable {n m d : Nat} {Γ : List (HF.Formula n)} {Δ : List (HF.Formula m)}
  {f : Fin 17 → Fin n} {g : Fin n → Fin m} {s : Fin 6 → Fin n} {G : HF.Formula 1}
  {σ z L Z l D M c : Fin n} {Λ : List (HF.Formula 0)}

def FixedRead (G : HF.Formula 1) (Λ : List (HF.Formula 0)) : Prop :=
  ∀ {n} {Γ : List (HF.Formula n)} {s : Fin 6 → Fin n} {f : Fin 17 → Fin n}
    {σ L Z l D M c : Fin n}, Supplied Γ G s Λ → Pf Γ (.mem σ (s 2)) 0 →
    Probe.Bounded Γ L (f 12) (f 11) (f 6) (f 5) (f 4) →
    Probe.Parts Γ c (f 10) (f 6) →
    Pf Γ (stage.view (Probe.Logic.slots f L Z l D M c) TheoryCode.fixed) 0 →
    depth (stage.view (Probe.Logic.slots f L Z l D M c) TheoryCode.fixed) ≤ 2^245 →
    Pf Γ (sat (s 2) (s 3) (f 10) σ) (2^243)

def Counter (Γ : List (HF.Formula n)) (f : Fin 17 → Fin n) (z : Fin n) : Prop :=
  ∀ {m} {Δ : List (HF.Formula m)} {g : Fin n → Fin m},
    Force.extend g Γ Δ → ∀ L Z l D M c,
    Probe.Bounded Δ L (g (f 12)) (g (f 11)) (g (f 6)) (g (f 5)) (g (f 4)) →
    Probe.Parts Δ c (g (f 10)) (g (f 6)) → AddSeed.Pf Δ (.mem (g z) L) 0 →
    Fits Δ (stage.view (Probe.Logic.slots (g ∘ f) L Z l D M c) TheoryCode.missing) (2^243)

def SchemeRead (G : HF.Formula 1) (Λ : List (HF.Formula 0)) : Prop :=
  ∀ {n} {Γ : List (HF.Formula n)} {s : Fin 6 → Fin n} {f : Fin 17 → Fin n} {σ : Fin n},
    Supplied Γ G s Λ → AddSeed.Pf Γ (number (f 10)) 0 → Pf Γ (.mem σ (s 2)) 0 →
    Pf Γ ((sat (s 2) (s 3) (f 10) σ).imp .bot) 0 →
    (∀ {m} {Δ : List (HF.Formula m)} {g : Fin n → Fin m}, Force.extend g Γ Δ →
      ∀ z, AddSeed.Pf Δ (number z) 0 → Counter Δ (g ∘ f) z → Pf Δ .bot (2^243+2^240)) →
    Pf Γ .bot (2^243+2^241)

private theorem failFixed {u p : HF.Formula n}
    (no : Pf Γ (p.imp .bot) 0)
    (run : depth u ≤ 2^245 → Pf (u::Γ) p (2^243)) :
    Fits Γ (u.imp .bot) (2^243+3) := by
  intro h
  have sub : depth u ≤ 2^245 := by rw [depth] at h; omega
  exact (ap (extra u no) (run sub)).impI.enlarge
    (max_le le_rfl (by unfold price Strong.K; omega)) (by decide)

private theorem missWith (p q₀ : MatrixEval.P) (fixed : ∀ {n} {Γ : List (HF.Formula n)} {s : Fin 6 → Fin n} {f : Fin 17 → Fin n}
    {σ L Z l D M c : Fin n}, Supplied Γ G s Λ → Pf Γ (.mem σ (s 2)) 0 →
    Probe.Bounded Γ L (f 12) (f 11) (f 6) (f 5) (f 4) →
    Probe.Parts Γ c (f 10) (f 6) →
    Pf Γ (stage.view (Probe.Logic.slots f L Z l D M c) p) 0 →
    depth (stage.view (Probe.Logic.slots f L Z l D M c) p) ≤ 2^245 →
    Pf Γ (sat (s 2) (s 3) (f 10) σ) (2^243)) (A : Supplied Γ G s Λ)
    (b : Probe.Bounded Γ L (f 12) (f 11) (f 6) (f 5) (f 4))
    (a : Probe.Parts Γ c (f 10) (f 6))
    (live : Pf Γ (.mem σ (s 2)) 0)
    (no : Pf Γ ((sat (s 2) (s 3) (f 10) σ).imp .bot) 0)
    (q : Fits Γ (stage.view (Probe.Logic.slots f L Z l D M c) q₀) (2^243)) :
    Fits Γ (stage.view (Probe.Logic.slots f L Z l D M c) (.both (.neg p) q₀)) (2^243+40) := by
  let τ := Probe.Logic.slots f L Z l D M c
  let u := stage.view τ p
  have r : Fits Γ (u.imp .bot) (2^243+3) := by
    refine failFixed no ?_
    intro sub
    have e := Force.addContext Γ u
    exact fixed (s:=s) (f:=f) (σ:=σ) (L:=L) (Z:=Z) (l:=l) (D:=D) (M:=M) (c:=c)
      (A.map e) (extra u live) (b.map e) (a.map e) (get List.mem_cons_self) sub
  exact (Stage.both (u:=stage) (f:=τ) (p:=.neg p) (q:=q₀) r q).pad (by decide)

private theorem miss (fixed : FixedRead G Λ) (A : Supplied Γ G s Λ)
    (b : Probe.Bounded Γ L (f 12) (f 11) (f 6) (f 5) (f 4))
    (a : Probe.Parts Γ c (f 10) (f 6))
    (live : Pf Γ (.mem σ (s 2)) 0)
    (no : Pf Γ ((sat (s 2) (s 3) (f 10) σ).imp .bot) 0)
    (q : Fits Γ (stage.view (Probe.Logic.slots f L Z l D M c) TheoryCode.missing) (2^243)) :
    Fits Γ (stage.view (Probe.Logic.slots f L Z l D M c) failed) (2^243+40) :=
  missWith (f:=f) (Z:=Z) (l:=l) (D:=D) (M:=M) TheoryCode.fixed TheoryCode.missing fixed A b a live no q

end Q5Bounds.Frontend.SetProof.Prepared.Tag
end
