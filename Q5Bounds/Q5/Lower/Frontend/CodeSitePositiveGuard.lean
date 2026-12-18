import Q5Bounds.Q5.Lower.Frontend.CodeSitePositiveGuardForm
import Q5Bounds.Q5.Lower.Frontend.CodeSitePositiveAnswer
import Q5Bounds.Q5.Lower.Frontend.CodeSiteTagInterpret

/-! # Reducing the prepared comparison to the readout at one number

The interpretation theorem for literal syntax is used on the guard,
with the new witness as its only bound variable. This argument leaves
the syntax of the arithmetic matrix completely unrestricted.
-/
noncomputable section
namespace Q5Bounds.Frontend.SetProof.Prepared.Comparison.Root
open Q5Bounds.Q5.Lower
open LaverWA0 VonNeumannArithmetic
open CodeInduction
open SetArithmetic (rename)
open GraphKit (depth depth_ex depth_and depth_rename)
open Strong (Pf pad get carry extra ap fit)
open Q5Bounds.Choice.Relativize (rel)
open HistoryAgreement.Graph (Ground)
open private LaverWA0.VonNeumannArithmetic.inductiveSet
  from Q5Bounds.Theory.VonNeumannArithmetic
open private Line.rename_number Line.rename_and Line.rename_ex
  from Q5Bounds.Q5.Lower.Frontend.CodeLineTheory
variable {n d : Nat} {Γ : List (HF.Formula n)} {U w x : Fin n}

open Row.MP (sat satDepth)
open Row.Propositional (law)
open HistoryAgreement (background)
open Search.Reflection.Operation.Forward.Joint (adjoinF)
open private HistoryAgreement.inputsToHistory
  from Q5Bounds.Q5.Lower.Frontend.CodeHistoryAgreementPrepared
variable {Ω : List (HF.Formula 1)} {G : HF.Formula 1}

theorem guardValid (paid : closedAtInput adjoinF ∈ Ω) : Guarded Ω G := by
  intro n Γ ρ w ν τ b c ext B uw o live lν nc tree hc
  have j := Force.comp (HistoryAgreement.inputsToHistory (background Ω) G) ext
  have F : Tag.Supplied Γ G (ρ ∘ Prepared.slots) [adjoinF] := by
    refine ⟨B,?_⟩
    intro v hv
    obtain rfl := List.mem_singleton.mp hv
    apply DecoderArithmetic.Values.closedMap j
    exact List.mem_append_right _ paid
  have args : Tag.Stack Γ (ρ 0) τ (fun _ : Fin 1 => w) := by
    rw [Tag.Stack]
    exact ⟨ν,lν,uw,o,trivial⟩
  rw [guardCode] at tree
  have sm := guardDepth (ρ 0) w
  have h := Tag.semantic F List.mem_cons_self live args (number (0 : Fin 1)) sm
    guardLiteral nc tree
  let R := rel (number (0 : Fin 1)) (ρ 0) (fun _ => w)
  have r : price (law (sat (ρ 0) (ρ 1) c τ) R) ≤ Strong.K := by
    simp only [price,Strong.K,R,law,depth,depth_and,satDepth]
    omega
  have proof : Pf Γ R (2^237+25) := ap (h.left r) hc
  let e := Force.addContext Γ R
  have ambient := numberOfGuard (w:=w) (B.ground.map e) (get List.mem_cons_self)
  exact pad (ambient.inlineProof proof) (by decide)

theorem comparison (inc : ∀ q ∈ Parse.extras, q ∈ Ω)
    (paid : closedAtInput adjoinF ∈ Ω) (small : depth G ≤ 2^245)
    (run : AnswerAt Ω G) :
    Pf (Prepared.response :: history (background Ω) G) Prepared.positive stageCost :=
  Comparison.comparison inc small (toRead inc (answer (guardValid paid) run))
end Q5Bounds.Frontend.SetProof.Prepared.Comparison.Root
end
