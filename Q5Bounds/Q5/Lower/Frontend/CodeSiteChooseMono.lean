import Q5Bounds.Q5.Lower.Frontend.CodeSiteChooseFire
import Q5Bounds.Q5.Lower.Frontend.CodeSiteChooseGraph
import Q5Bounds.Q5.Lower.Frontend.ForcingJointEarly
import Q5Bounds.Q5.Lower.Frontend.ForcingSignedOrder

/-! Read and write entries in the retained order tables. -/
noncomputable section
namespace Q5Bounds.Frontend.SetProof.Prepared.Bearing.HeadSite.Five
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

open GraphKit.Orders (cutF edgeF relationF)
open PinBuild
open private Joint.Ordinals.readEntry from Q5Bounds.Q5.Lower.Frontend.ForcingJointEarly
variable {s t y a w v u D E : Fin n} {σ : Fin 10 → Fin n}

private theorem currentSteps (Ω : List (HF.Formula 1)) : Order.Rules (setupTheory Ω) :=
  let p : Order.Steps (setupTheory Ω) :=
    Order.fromOrdinary (inputKept (.tail _ (.tail _ (.tail _ List.mem_cons_self))))
      (setupOrder Ω)
  p.rules (orderInputs Ω).equality

private theorem currentPair (i : Force.extend f (context (setupTheory Ω)) Γ) :
    pairLaw n ∈ Γ := by
  have p : closedAtInput (PureZFCore.sentence .pairing) ∈ setupTheory Ω := inputPairing _
  have r := original i _ (.tail _ p)
  rw [closedAtInput, Line.rename_comp, show (fun _ : Fin 1 => f 18) ∘ Fin.elim0 =
    Fin.elim0 from funext fun i => i.elim0] at r
  exact r

theorem readOrder (i : Force.extend f (context (setupTheory Ω)) Γ)
    (h : Pf Γ (Pin.relation w s) 48)
    (p : Pf Γ (entry w x y) 0) : Pf Γ (relationF s x y) (2^230+195) := by
  have k : Order.Inputs (setupTheory Ω) Γ (f 18) := fun _ h => original i _ (.tail _ h)
  let P := Order.describes edgeF w s
  have a := Joint.Ordinals.readEntry (R:=w) (s:=s) (d:=x) (c:=y) (currentSteps Ω)
    (k.push P) (get List.mem_cons_self) (extra P p)
  exact a.inlineProof h

theorem writeOrder (i : Force.extend f (context (setupTheory Ω)) Γ)
    (h : Pf Γ (Pin.relation w s) 48)
    (p : Pf Γ (relationF s x y) d) (q : Pf Γ (relationF s y y) d) :
    Pf Γ (entry w x y) (48+(max d 512+256)) := by
  let P := Order.describes edgeF w s
  have a := Joint.Ordinals.writeAt (D:=w) (s:=s) (get (u:=P) List.mem_cons_self)
    (.tail P (currentPair i)) (extra P p) (extra P q)
  exact a.inlineProof h

end Q5Bounds.Frontend.SetProof.Prepared.Bearing.HeadSite.Five
end
