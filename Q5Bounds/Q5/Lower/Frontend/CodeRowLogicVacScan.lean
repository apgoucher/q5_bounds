import Q5Bounds.Q5.Lower.Frontend.CodeRowLogicVacData
import Q5Bounds.Q5.Lower.Frontend.CodeRowLogicMissingLength

/-! # The two scanner tests left after construction of the vacuity countertable

Both projections run at the scanner's own numerical assignments.  Each
field of the packet is available at these assignments before any test
of a relational row.
-/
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

open Special.Counter (Length withLength)

def Scans (Γ : List (HF.Formula n)) (ρ : Fin 20 → Fin n) (r l b M : Fin n) : Prop :=
  Fits Γ (Special.Counter.stage.view (Special.Counter.slots ρ r l b M) Inst.closeCheck) priceLimit ∧
  Fits Γ (Special.Counter.stage.view (Special.Counter.slots ρ r l b M) (absent 1)) priceLimit

def Scan : Prop :=
  ∀ {n : Nat} {Γ : List (HF.Formula n)} {f : Fin 17 → Fin n}
      {e i x c r l M v b : Fin n},
    FilterData Γ f e i x c r l M v b → Length Γ r l → Base Γ →
    ∀ L Z l₀ D M₀ h o a b₀ z w,
    Bounded Γ L (f 12) (f 11) (f 6) (f 5) (f 4) →
    Parts Γ h (f 10) (f 6) → AddSeed.Pf Γ (number o) 0 →
    AddSeed.Pf Γ (numeralF o 1) 0 →
    Room Γ L e o (f 10) (f 10) a b₀ z w →
    Small Γ L r (2^230) → Small Γ L l (2^230) →
    Small Γ L b (2^230) → Small Γ L M (2^230) →
    Scans Γ (querySlots f L Z l₀ D M₀ h e o (f 10) (f 10) a b₀ z w) r l b M

theorem FilterData.missing (data : FilterData Γ f e i x c r l M v b)
    (len : Length Γ r l) (pack : Packet Γ s r l b M) (run : Scan) :
    Missing Γ f 1 e (f 10) (f 10) s := by
  apply pack.missing
  intro m Δ g j A L Z l₀ D M₀ h o a b₀ z w bounds head ss no lit room
  have rr := pack.radius.access j A pack.index bounds.nl ss
  have ll := pack.length.access j A pack.index bounds.nl ss
  have bb := pack.value.access j A pack.index bounds.nl ss
  have mm := pack.modulus.access j A pack.index bounds.nl ss
  have t := run (data.map j) (len.map j) A L Z l₀ D M₀ h o a b₀ z w
    bounds head no lit room rr ll bb mm
  exact ⟨(data.span.map j).check (f:=g ∘ f) A,t⟩

end Q5Bounds.Frontend.SetProof.Row.Rejection.Probe.Logic.Vac
end
