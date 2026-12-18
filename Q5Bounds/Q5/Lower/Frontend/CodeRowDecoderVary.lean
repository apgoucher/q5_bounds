import Q5Bounds.Q5.Lower.Frontend.CodeRowDecoderWitness
import Q5Bounds.Q5.Lower.Frontend.CodeRowDecoderStack

/-! # Changing the assignment beneath a universal quantifier

The child is checked with the new head and stack still formal. To give it
the ordinary membership guard, first prove that the stack is live using
closure of the universe and then discharge that temporary hypothesis.
-/
noncomputable section
namespace Q5Bounds.Frontend.SetProof.Row.Rejection
open Q5Bounds.Q5.Lower
open LaverWA0 VonNeumannArithmetic
open CodeInduction
open SetArithmetic (rename)
open GraphKit (depth)
open Strong (Pf get pad)
open HistoryAgreement.Graph (Ground)
variable {n d : Nat} {Γ : List (HF.Formula n)} {U D x y : Fin n}

private theorem varyAt (step : ∀ {m : Nat} {Δ : List (HF.Formula m)} {f : Fin n → Fin m},
    Force.extend f Γ Δ → ∀ h τ, Pf Δ (.mem h (f U)) 0 →
    Pf Δ (VonNeumannArithmetic.ordered h (f x) τ) 0 →
    Pf Δ (MP.sat (f U) (f D) (f y) τ) d) : Pf Γ (onStacks U D y x) (d+12) := by
  let P := HF.Formula.mem 0 U.succ
  let Q := VonNeumannArithmetic.ordered 1 x.succ.succ 0
  let Δ := P :: Γ.map (rename Fin.succ)
  let Θ := Q :: Δ.map (rename Fin.succ)
  have u := Force.comp (Strong.bind Γ P) (Strong.bind Δ Q)
  have h : Pf Θ (.mem 1 U.succ.succ) 0 :=
    Strong.raise Q (get (Γ:=Δ) (p:=P) List.mem_cons_self)
  have t := step u 1 0 h (get List.mem_cons_self)
  apply t.impI.allI.impI.allI.enlarge _ le_rfl
  simp only [price,P,Q,depth,Strong.K,DecoderLookup.orderedDepth,MP.satDepth]
  decide

theorem vary (G : Ground Γ U) (live : Pf Γ (.mem x U) 8192)
    (step : ∀ {m : Nat} {Δ : List (HF.Formula m)} {f : Fin n → Fin m},
      Force.extend f Γ Δ → ∀ h τ, Pf Δ (.mem h (f U)) 0 →
      Pf Δ (VonNeumannArithmetic.ordered h (f x) τ) 0 → Pf Δ (.mem τ (f U)) 8192 →
      Pf Δ (MP.sat (f U) (f D) (f y) τ) d) :
    Pf Γ (onStacks U D y x) (d+9000) := by
  refine pad (varyAt (d:=8448+d) ?_) (by omega)
  intro m Δ f k h τ uh ordered
  have a := liveStack (G.map k) (Strong.carry k live) uh ordered
  let R := HF.Formula.mem τ (f U)
  have u := Force.comp k (Force.addContext Δ R)
  have v := step (f:=f) u h τ (Strong.extra R uh) (Strong.extra R ordered)
    (get List.mem_cons_self)
  exact v.inlineProof a

end Q5Bounds.Frontend.SetProof.Row.Rejection
end
