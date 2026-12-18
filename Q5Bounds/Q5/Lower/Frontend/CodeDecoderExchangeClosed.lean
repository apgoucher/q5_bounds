import Q5Bounds.Q5.Lower.Frontend.CodeDecoderExchangeGround
import Q5Bounds.Q5.Lower.Frontend.CodeRowExchangeInduction

/-! # Closed ground unpairing and the parser after additive interchange

The exchange induction now has all its arithmetic inputs. On the
ground it gives a raw proof of the universal unpairing law. In an
inner list the proof is reusable whenever that list supplies the same
set laws and Separation instances. -/
noncomputable section
namespace Q5Bounds.Frontend.SetProof.DecoderArithmetic.Unpair.Ground
open Q5Bounds.Q5.Lower
open LaverWA0 VonNeumannArithmetic
open CodeInduction CodeInduction.ForcedFinish
open SetArithmetic (rename)
open GraphKit (depth depth_rename)
open Source (Deduction)
open AddSeed (Pf K)
open private renameId from Q5Bounds.Q5.Lower.Frontend.CodeSetBlock
variable {Ω Λ : List (HF.Formula 1)} {n : Nat} {Γ : List (HF.Formula n)}

theorem Facts.interchange (F : Facts Γ) : LeftProof.Exchange Γ :=
  Interchange.derive F.data F.comparison F.addition F.exchange

theorem Facts.multiply (F : Facts Γ) : Left Γ :=
  LeftProof.derive F.data F.interchange F.product F.comparison

theorem Facts.step (F : Facts Γ) : Pf Γ (Order.closed n nextF) (2^224) :=
  Unpair.next F.data F.order F.multiply

theorem Facts.split (F : Facts Γ) : Pf Γ (Order.closed n DecoderArithmetic.unpair) (2^224+347) :=
  byInduction F.data.seed F.unpair (AddSeed.pad (firstFromSets F.data.basis.env) (by decide))
    F.step

theorem exchange : LeftProof.Exchange laws := facts.interchange

private theorem raw {p : HF.Formula 0} {d : Nat} (a : Pf laws (Order.closed 0 p) d) :
    Deduction start (Line.read p Fin.elim0) K (2^224+d) := by
  rw [Order.closed,show (Fin.elim0 : Fin 0 → Fin 0) = id from funext fun i => i.elim0,
    renameId] at a
  exact a.transport le_rfl supply

theorem multiplication :
    Deduction start (Line.read mulLeft Fin.elim0) K (2^224+2^218) :=
  raw facts.multiply

theorem successor :
    Deduction start (Line.read nextF Fin.elim0) K (2^224+2^224) :=
  raw facts.step

theorem split :
    Deduction start (Line.read unpair Fin.elim0) K (2^225+347) :=
  raw (p:=unpair) (d:=2^224+347) facts.split

theorem addUnpair (h : Background Ω) :
    Background (closedAtInput unpair :: Ω) :=
  h.consClosed split (by decide) (by decide)

theorem parseFromTwo (F : Facts Λ)
    (common : D (Prepared.inputs Λ) (closedAtInput Path.common) (2^243))
    (cancel : D (Prepared.inputs Λ) (closedAtInput Path.cancel) (2^243)) :
    D (Prepared.inputs Λ) (Prepared.telescope 1 3 Prepared.parsed) Prepared.stageCost :=
  Values.parseFromThree F.data F.unpair F.step common cancel

end Q5Bounds.Frontend.SetProof.DecoderArithmetic.Unpair.Ground
end
