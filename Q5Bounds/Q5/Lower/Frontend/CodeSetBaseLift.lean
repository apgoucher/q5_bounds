import Q5Bounds.Q5.Lower.Frontend.CodeSetBase

/-! # Using the four free slots of a fixed law in any future context -/
noncomputable section
namespace Q5Bounds.Frontend.SetProof.Force
open Q5Bounds.Q5.Lower
open LaverWA0 VonNeumannArithmetic
open CodeInduction CodeInduction.ForcedFinish
open Q5Bounds.Choice.SetForcing
open Superhuge.GroundTransfer
open SetArithmetic (rename two three)
open GraphKit (depth depth_rename)

variable {n m r s d e k : Nat} {Γ : List (HF.Formula n)}
    {Δ : List (HF.Formula m)} {a b : HF.Formula r}
    {p q : Fin n} {σ : Fin r → Fin n}

open private Atoms.extension from Q5Bounds.Q5.Lower.Frontend.CodeSetAtoms
open private renameId from Q5Bounds.Q5.Lower.Frontend.CodeSetBlock
variable {Ω : List (HF.Formula 1)}

private theorem future {f : Fin 16 → Fin m} (h : extend f (Atoms.context Ω) Δ) :
    extend (f ∘ Atoms.old) (Prepare.site :: raised Ω) Δ :=
  comp (fun _ i => List.mem_map_of_mem i) h

private theorem here (Ω : List (HF.Formula 1)) :
    extend id (Atoms.context Ω) (Atoms.context Ω) := by
  intro u hu
  rwa [renameId]

private theorem orderOf {f : Fin 16 → Fin m}
    (r : Pf (Atoms.context Ω) Atoms.reflexivity (2^238))
    (t : Pf (Atoms.context Ω) Atoms.transitivity (2^238))
    (h : extend f (Atoms.context Ω) Δ) : OrderAt Δ (Atoms.site.map f) where
  refl p := carry (Atoms.extension (future h) p p p p) r
  trans p q u := carry (Atoms.extension (future h) p q u u) t

theorem order
    (r : Pf (Atoms.context Ω) Atoms.reflexivity (2^238))
    (t : Pf (Atoms.context Ω) Atoms.transitivity (2^238)) :
    Preorder (Atoms.context Ω) Atoms.site :=
  ⟨orderOf r t (here Ω), fun h => orderOf r t h⟩

private theorem regularOf {f : Fin 16 → Fin m}
    (r : Pf (Atoms.context Ω) (Atoms.regularity (.mem 0 1)) (2^240))
    (h : extend f (Atoms.context Ω) Δ) (p x y : Fin m) :
    Pf Δ (regMem (Atoms.site.map f) p x y) (2^240) := by
  have t := carry (Atoms.extension (future h) p p x y) r
  simp only [Atoms.regularity,rename,tr,Line.Ground.renameTranslate,SetArithmetic.two_map] at t
  exact t

theorem membership (r : Pf (Atoms.context Ω) (Atoms.regularity (.mem 0 1)) (2^240)) :
    MemberLaw (Atoms.context Ω) Atoms.site :=
  ⟨regularOf r (here Ω), fun h => regularOf r h⟩

end Q5Bounds.Frontend.SetProof.Force
end
