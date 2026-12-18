import Q5Bounds.Q5.Lower.Frontend.CodeSearchReflectFinish

/-! # Discharging both local reflection hypotheses in the set calculus

The input theory stays fixed. A temporary reflection sentence is added
only on the branch that uses it. -/
noncomputable section
namespace Q5Bounds.Frontend.SetProof.Search.Reflection
open Q5Bounds.Q5.Lower
open LaverWA0
open CodeInduction
open Force
open GraphKit (depth)
open private Search.outputAux from Q5Bounds.Q5.Lower.Frontend.CodeExtractReturn
variable {Ω : List (HF.Formula 1)}

/-- Reflection is a derived rule. Its proof is charged only once. -/
theorem Inputs.output (s : Inputs Ω) :
    Pf (returning ++ raised Ω) outputF (2^254) := by
  let B := reflectF MatrixEval.check
  let Γ := B :: Ω
  have i : Force.extend id (atSite Ω) (Prepare.site :: context Γ) := by
    apply Atoms.EqLogic.keep
    intro u hu
    rcases List.mem_cons.mp hu with rfl | h
    · exact List.mem_cons_self
    · exact .tail _ (List.mem_append.mpr (.inr (.tail _ h)))
  have inc : ∀ v ∈ context Γ, v ∈ Prepare.site :: context Γ := fun _ h => .tail _ h
  have b := s.site.data.map i
  have a := Search.outputAux inc (s.site.order.map i) b.order b.congruence
    (Force.Decisions.map (Force.DecisionInput.expand s.decision) i) List.mem_cons_self
  have site : Pf (context Γ) Prepare.site 24 := (data Γ).1
  have move : ∀ u ∈ context Γ, u ∈ last B :: context Ω := by
    intro u hu
    rcases List.mem_append.mp hu with h | h
    · exact .tail _ (List.mem_append.mpr (.inl h))
    rcases List.mem_cons.mp h with rfl | h
    · exact List.mem_cons_self
    exact .tail _ (List.mem_append.mpr (.inr h))
  have j : Force.extend (fun _ => Fin.last 11) Ω (context Ω) :=
    fun _ h => List.mem_append.mpr (.inr (List.mem_map_of_mem h))
  exact pad (((a.inlineProof site).weaken move).inlineProof (carry j (check s))) (by decide)

open Prepared (chosen localAt checkSlots location)

private theorem rejectSmall : depth (matrix MatrixEval.reject) ≤ 2^244 :=
  (Nat.le_add_right _ _).trans Prepared.RejectSize.last

private theorem localRule {R : MatrixEval.P} (s : Inputs Ω) (z : depth (matrix R) ≤ 2^244) :
    Pf Ω (reflectF R) (2^253-2048) :=
  pad (reflect (numerical s.rules s.equations R) z) (by unfold cost; omega)

private theorem formulaSmall {R : MatrixEval.P} (small : depth (matrix R) ≤ 2^244) :
    depth (reflectF R) ≤ 2^253 + 3 := by
  have z := reflectDepth (small.trans (by decide : 2^244 ≤ 2^250))
  simp only [reflectF,depth]
  omega

private theorem priceInitial : price Prepared.initial + 64 ≤ K := by
  rw [Prepared.initial]
  exact Prepared.initialPrice

private theorem room {p q : HF.Formula 1} (ok : depth p ≤ 2^253 + 3)
    (r : price q + 64 ≤ K) : max (max K (price (.imp p q))) K ≤ K := by
  simp only [price,depth,K] at r ⊢
  omega

/-- Introduce the negative test locally, then discharge it by a cut
    outside the five existential eliminations. -/
private theorem initialAux (s : Inputs Ω) {B : HF.Formula 1}
    {Δ : List (HF.Formula 1)} {G : HF.Formula 1} {R : HF.Formula 6}
    (stages : Prepared.Stages Δ G)
    (small : depth R ≤ 2^252)
    (start : Pf (Line.acceptable :: Ω) (chosen R) (2^253-2048))
    (bound : ∀ u ∈ Δ, depth u ≤ 2^246)
    (live : Pf (localAt Ω R) (tr location 0 checkSlots
      (VonNeumannArithmetic.number (0 : Fin 1))) (2^252))
    (facts : ∀ u ∈ Δ, Pf (localAt Ω R) (tr location 0 checkSlots u) floorHeight)
    (eqn : reflectF MatrixEval.reject = B)
    (law : Pf Ω B (2^253-2048))
    (ok : depth B ≤ 2^253 + 3) :
    Pf (Line.acceptable :: Ω) Prepared.initial (2^253-1024) := by
  let Γ := B :: Ω
  have i : Force.extend id (atSite Ω) (atSite Γ) := by
    apply Atoms.EqLogic.keep
    intro u hu
    rcases List.mem_cons.mp hu with rfl | h
    · exact List.mem_cons_self
    exact .tail _ (.tail _ h)
  have j : ∀ u ∈ Line.acceptable :: Ω, u ∈ Line.acceptable :: Γ := by
    intro u hu
    rcases List.mem_cons.mp hu with rfl | h
    · exact List.mem_cons_self
    exact .tail _ (.tail _ h)
  have k : ∀ u ∈ localAt Ω R, u ∈ localAt Γ R := by
    intro u hu
    rcases List.mem_cons.mp hu with rfl | h
    · exact List.mem_cons_self
    rcases List.mem_cons.mp h with rfl | h
    · exact .tail _ List.mem_cons_self
    obtain ⟨v,hv,rfl⟩ := List.mem_map.mp h
    exact .tail _ (.tail _ (List.mem_map_of_mem (j v hv)))
  have a := s.site.data.map i
  have mem : reflectF MatrixEval.reject ∈ Γ := List.mem_cons.mpr (.inl eqn)
  have screen := Prepared.screenAt (s.site.order.map i) a
    (Force.Decisions.map (Force.DecisionInput.expand s.decision) i)
    small mem (live.weaken k)
  have step := stages.initialTight a small (start.weaken j) bound screen
    (fun u h => (facts u h).weaken k)
  have reorder : ∀ u ∈ Line.acceptable :: Γ, u ∈ B :: Line.acceptable :: Ω := by
    intro u hu
    rcases List.mem_cons.mp hu with rfl | h
    · exact .tail _ List.mem_cons_self
    rcases List.mem_cons.mp h with rfl | h
    · exact List.mem_cons_self
    exact .tail _ (.tail _ h)
  have law' : Pf (Line.acceptable :: Ω) B (2^253-2048) :=
    law.weaken fun _ h => .tail _ h
  exact (law'.cut (step.weaken reorder)).enlarge (room ok priceInitial)
    (by decide)

theorem Inputs.initial (s : Inputs Ω)
    {Δ : List (HF.Formula 1)} {G : HF.Formula 1} {R : HF.Formula 6}
    (stages : Prepared.Stages Δ G)
    (small : depth R ≤ 2^252)
    (start : Pf (Line.acceptable :: Ω) (chosen R) (2^253-2048))
    (bound : ∀ u ∈ Δ, depth u ≤ 2^246)
    (live : Pf (localAt Ω R) (tr location 0 checkSlots
      (VonNeumannArithmetic.number (0 : Fin 1))) (2^252))
    (facts : ∀ u ∈ Δ, Pf (localAt Ω R) (tr location 0 checkSlots u) floorHeight) :
    Pf (Line.acceptable :: Ω) Prepared.initial (2^253-1024) :=
  initialAux s stages small start bound live facts rfl (localRule s rejectSmall)
    (formulaSmall rejectSmall)

end Q5Bounds.Frontend.SetProof.Search.Reflection
end
