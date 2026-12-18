import Q5Bounds.Q5.Lower.Frontend.CodeRowLogicVacFilter
import Q5Bounds.Q5.Lower.Frontend.CodeRowLogicMissingSpan
import Q5Bounds.Q5.Lower.Frontend.CodeRowLogicVacRows

/-! # A filtered table before and after the scanner chooses its registers -/
noncomputable section
namespace Q5Bounds.Frontend.SetProof.Row.Rejection.Probe.Logic.Vac
open Q5Bounds.Q5.Lower
open LaverWA0 VonNeumannArithmetic
open CodeInduction
open Source.Forcing.Arithmetic.Test (pairF numeralF)
open MatrixEval.RejectPath (Pattern)
open MP.Witness.Reach (Base)
open Strong (Pf pad fit get extra carry)
open SetArithmetic (rename)
open GraphKit (depth depth_and)
open HistoryAgreement.Graph (Ground)
open MP (sat satDepth)
open Recognize (site)
open Propositional (law)
variable {n m d k : Nat} {Γ : List (HF.Formula n)} {Δ : List (HF.Formula m)}
    {U D x y t z a b c σ : Fin n}
    {ps : List (HF.Formula 5)} {f : Fin 17 → Fin n} {g : Fin n → Fin m}

open Special.Alignment (row rowMap rowSize changeRow)
open MP.Tag (cancel mapPair mapLit conflict)
open MP.Tag.Shell (injective)
open Strong (ap)
variable {T e p i j l r M H J w h v s u B : Fin n}

open DecoderArithmetic.Values (closedMap)
open MP.Witness.Reach.Pure (Mod Div)
open Logic.Finite (Stage Bit)
open Strong (room)
open GraphKit (depth_rename)
open Source.Forcing.Decoder (four four_map)
open Special.Alignment (Address member memberSize code codeSize)
open private Line.rename_comp from Q5Bounds.Q5.Lower.Frontend.CodeLineTheory
variable {form : Bool} {q : HF.Formula n}

open Special.Counter (Packet Span withSpan priceLimit absent)
open Special (Room querySlots transferCost Missing)
open DecoderArithmetic.Values (num)
open MatrixEval.RejectPath
open Trail (Fits Small)
variable {L Z w₀ h₀ : Fin n}

structure FilterData (Γ : List (HF.Formula n)) (f : Fin 17 → Fin n)
    (e i x c r l M v b : Fin n) : Prop where
  active : Force.extend f seeded Γ
  fees : Paid Γ additional
  nz : AddSeed.Pf Γ (number e) 0
  zero : AddSeed.Pf Γ (empty e) 0
  span : Span Γ r e i x (f 10) (f 10)
  table : Filtered Γ (f (site 2)) (f (site 4)) (f (site 3)) e (f 10) c l M v
  path : Deleted Γ e (f 10) c (f (site 2)) (f (site 4)) (f (site 3))
  nr : AddSeed.Pf Γ (number r) 0
  nl : AddSeed.Pf Γ (number l) 0
  nm : AddSeed.Pf Γ (number M) 0
  nv : AddSeed.Pf Γ (number v) 0
  nb : AddSeed.Pf Γ (number b) 0
  step : AddSeed.Pf Γ (successor v b) 0

theorem FilterData.map (a : FilterData Γ f e i x c r l M v b)
    (j : Force.extend g Γ Δ) :
    FilterData Δ (g ∘ f) (g e) (g i) (g x) (g c) (g r) (g l) (g M) (g v) (g b) := by
  have eq := DecoderArithmetic.Values.carry j a.zero
  have s := DecoderArithmetic.Values.carry j a.step
  exact ⟨Force.comp a.active j,a.fees.map j,num j a.nz,eq,a.span.map j,a.table.map j,a.path.map j,
    num j a.nr,num j a.nl,num j a.nm,num j a.nv,num j a.nb,s⟩

end Q5Bounds.Frontend.SetProof.Row.Rejection.Probe.Logic.Vac
end
