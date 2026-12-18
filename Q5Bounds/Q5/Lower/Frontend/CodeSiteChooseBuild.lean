import Q5Bounds.Q5.Lower.Frontend.CodeSiteChooseChain

/-! # Paying for both mixtures inside the actual nineteen-slot scope

The first comparison makes the middle set a member of P_v. The second
comparison makes the last set a member of P_b. Projection to v is
proved by the construction itself and has no independent premise. -/
noncomputable section
namespace Q5Bounds.Frontend.SetProof.Prepared.Bearing.HeadSite.Five.Mixing
open Q5Bounds.Q5.Lower
open LaverWA0 VonNeumannArithmetic
open CodeInduction CodeInduction.ForcedFinish
open SetArithmetic (rename two three)
open GraphKit
open Force
open private Line.rename_comp Line.rename_and Line.rename_ex Line.rename_number
  from Q5Bounds.Q5.Lower.Frontend.CodeLineTheory
open Q5Bounds.Frontend.SetProof.Order
open Order.Compose
open Q5Bounds.Theory (ordinalFormula)
variable {n m d : Nat} {Γ : List (HF.Formula n)} {Δ : List (HF.Formula m)}
  {Ω : List (HF.Formula 1)} {f : Fin 19 → Fin n} {b x c L N : Fin n}

open Q5Bounds.Choice.SetForcing.Term (rowF hasF unionF)
open GraphKit.Orders (regularF cutF inLevelF dep_in dep_cut)
variable {M V H B D η e w τ i p y a : Fin n}
open GraphKit.Orders (relationF stepF dep_relation dep_step dep_triple)
open Decide PinBuild
open GroundRules (Rule Ready)
open private renameId from Q5Bounds.Q5.Lower.Frontend.CodeSetBlock
variable {s t X Y U v k g : Fin n} {Q : HF.Formula n}

open private Order.recordFits from Q5Bounds.Q5.Lower.Frontend.CodeOrderCompose

variable {h u q : Fin n}

def slots (f : Fin 19 → Fin n) (u q : Fin n) : Fin 21 → Fin n :=
  Fin.cases q (Fin.cases u f)

theorem Stage.valid (top : Stage Γ g b V)
    (a : Pf Γ (Pin.carrier D b) 48)
    (h : Pf Γ (stepF g b u u) (2^249)) :
    Pf Γ (.mem u D) (2^249+37) := by
  have u₀ := Order.introduce (top.history.andI h (Order.recordFits g b u u))
  exact ap (readCarrier a u).2 u₀

def target (f : Fin 19 → Fin n) := rename f (telescope 19 2 Four)

theorem targetDepth (f : Fin 19 → Fin n) : depth (target f) ≤ 430 := by
  have l := fourDepth
  rw [target,depth_rename,telescopeDepth]
  omega

def answered (f : Fin 19 → Fin n) (u q : Fin n) :=
  andF (rename (slots f u q ∘ middle) Saved.triggerF)
    (rename (slots f u q ∘ lastMix) Saved.triggerF)

def FirstValid (Ω : List (HF.Formula 1)) :=
  ∀ {n : Nat} {Γ : List (HF.Formula n)} {f : Fin 19 → Fin n},
    Force.extend f (context (setupTheory Ω)) Γ →
    Order.Compose.Joint.Ordinals.Inputs Γ → Ready Γ rules →
    ∀ g X U V h u, First Γ f g X U V h u → Pf Γ (stepF g (f 15) u u) (2^249)

def SecondValid (Ω : List (HF.Formula 1)) :=
  ∀ {n : Nat} {Γ : List (HF.Formula n)} {f : Fin 19 → Fin n},
    Force.extend f (context (setupTheory Ω)) Γ →
    Order.Compose.Joint.Ordinals.Inputs Γ → Ready Γ rules →
    ∀ g X U V h u q, Second Γ f g X U V h u q →
      Pf Γ (stepF g (f 16) q q) (2^249) ∧ Pf Γ (answered f u q) (2^249)

theorem Second.finish (v : Second Γ f g X U V h u q)
    (i : Force.extend f (context (setupTheory Ω)) Γ)
    (s : Pf Γ (stepF g (f 16) q q) (2^249))
    (ok : Pf Γ (answered f u q) (2^249)) :
    Pf Γ (target f) (2^249+85) := by
  have a := v.chain.top.valid (tables i).b.carrier s
  have r : Pf Γ (rename (slots f u q) Four) (2^249+61) := by
    have small : depth (rename (slots f u q) Four) ≤ 430 := by
      rw [depth_rename]
      exact fourDepth.trans (by decide)
    suffices t : Goal Γ (rename (slots f u q) Four) (2^249+61) from t small
    simp only [Four,Line.rename_and,rename,renCut,Line.rename_comp]
    exact (done a).leftRight ((done v.last).leftRight (done ok))
  have j := closeBlock (r:=19) (m:=2) (u:=Four) (f:=slots f u q)
    r (fits (by rw [telescopeDepth]; have h := fourDepth; omega))
  have e₀ : slots f u q ∘ shiftSlots 19 2 = f := funext fun _ => rfl
  rw [e₀] at j
  exact j

theorem build (i : Force.extend f (context (setupTheory Ω)) Γ)
    (k : Order.Compose.Joint.Ordinals.Inputs Γ) (a : Ready Γ rules)
    (one : FirstValid Ω) (two : SecondValid Ω) :
    Pf Γ (target f) (2^251) := by
  apply pad (d:=2^249+37+(2^249+85+2^158)+2^229) _ (by decide)
  refine firstMix (d:=2^249+37+(2^249+85+2^158)) i k a (targetDepth f) ?_
  intro m Δ j ix g X U V h u r
  let b := HF.Formula.mem u (j (f 2))
  have t := Force.comp i ix
  have v := one t (k.map ix) (a.map ix) g X U V h u r
  have live := r.chain.middle.valid (tables t).v.carrier v
  let l := Joint.push Δ b
  unfold target
  rw [Line.rename_comp]
  refine Deriv.inlineProof (v:=b) ?_ live
  have t' := Force.comp t l
  have k' := (k.map ix).map l
  have a' := (a.map ix).map l
  refine (r.map l).second (d:=2^249+85) t' k' a' (get List.mem_cons_self)
    (targetDepth (j ∘ f)) ?_
  intro y Λ p iy q z
  have w := Force.comp t' iy
  obtain ⟨step,ok⟩ := two w (k'.map iy) (a'.map iy) _ _ _ _ _ _ q z
  rw [Line.rename_comp]
  exact z.finish w step ok

open Search.Reflection.Operation.Forward.Joint
open private registeredClosed ordinalRule from Q5Bounds.Q5.Lower.Frontend.CodeSiteChooseFour

private theorem retained {p : HF.Formula 1} (h : p ∈ Ω) :
    p ∈ Five.initial (Lookup.seedSelected [] Ω) := by
  apply keptInitial
  exact List.mem_append_right _ (List.mem_append_right _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ h)))))))

attribute [local irreducible] context setupTheory Four

/-- In the actual selected site, the local obligations for the two
concrete mixtures suffice. No condition or history is given externally. -/
theorem assemble (paid : ∀ r ∈ rules, closedAtInput r.sentence ∈ Ω)
    (one : FirstValid (Five.initial (Lookup.seedSelected [] Ω)))
    (two : SecondValid (Five.initial (Lookup.seedSelected [] Ω))) :
    Pf (context (Lookup.target (Lookup.seedSelected [] Ω))) (telescope 19 2 Four)
      (2^253-3307) := by
  let Ξ := Five.initial (Lookup.seedSelected [] Ω)
  let Δ := context (setupTheory Ξ)
  have i : Force.extend id Δ Δ := fun p h => by rw [renameId]; exact h
  have left := ordinalRule (r:=GroundRules.left) Ω (.tail _ List.mem_cons_self)
  have right := ordinalRule (r:=GroundRules.right) Ω (.tail _ (.tail _ List.mem_cons_self))
  have k : Order.Compose.Joint.Ordinals.Inputs Δ :=
    ⟨groundAt Ξ,registeredClosed i (setupExt _),
     registeredClosed i (setupKept left),registeredClosed i (setupKept right)⟩
  have a : Ready Δ rules :=
    fun r hr => registeredClosed i (setupKept (retained (paid r hr)))
  have h := build (Ω:=Ξ) i k a one two
  rw [target,renameId] at h
  exact pad h (by decide)

end Q5Bounds.Frontend.SetProof.Prepared.Bearing.HeadSite.Five.Mixing
end
