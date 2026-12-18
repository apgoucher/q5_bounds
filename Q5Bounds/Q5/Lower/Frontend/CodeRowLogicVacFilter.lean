import Q5Bounds.Q5.Lower.Frontend.CodeRowLogicVacWith
import Q5Bounds.Q5.Lower.Frontend.CodeRowLogicMissingBuild

/-! # Sending the filtered table through the common scanner packet -/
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

open Special.Counter (Packet withPacket)
open DecoderArithmetic.Values (num)
open private renameId from Q5Bounds.Q5.Lower.Frontend.CodeSetBlock

theorem filter (A : Base Γ) (G : Ground Γ U) (fees : Paid Γ additional)
    (nr : AddSeed.Pf Γ (number r) 0) (nl : AddSeed.Pf Γ (number l) 0)
    (T D e p c : Fin n) (sz : depth q ≤ 2^245)
    (use : ∀ {m : Nat} {Δ : List (HF.Formula m)} {g : Fin n → Fin m},
      Force.extend g Γ Δ → ∀ s M v b, Packet Δ s (g r) (g l) b M →
      AddSeed.Pf Δ (number M) 0 → AddSeed.Pf Δ (number v) 0 →
      AddSeed.Pf Δ (number b) 0 → AddSeed.Pf Δ (successor v b) 0 →
      Filtered Δ (g U) (g T) (g D) (g e) (g p) (g c) (g l) M v →
        Pf Δ (rename g q) d) :
    Pf Γ q (max (d+25000) (2^232+2^230)+10100) := by
  refine withFiltered (d:=d+25000) A G
    (fees.tests _ (by simp [additional])) (fees.tests _ (by simp [additional]))
    (fees.tests _ (by simp [additional])) (fees.tests _ (by simp [additional]))
    (AddSeed.pad nl (by decide)) T D e p c sz ?_
  intro m Δ f j M v nM nv H
  have sz' : depth (rename f q) ≤ 2^245 := by rw [depth_rename]; exact sz
  refine Trail.nextNumber (d:=d+24000) (A.map j) nv sz' ?_
  intro k Θ g i b nb sb
  have u := Force.comp j i
  refine withPacket (A.map u) (num u nr) (num u nl) nb (num i nM)
    (by rw [depth_rename];exact sz') ?_
  intro Ξ h s packet
  have sb' := DecoderArithmetic.Values.carry h sb
  rw [renameId] at sb'
  have nm := num h (num i nM)
  have nv' := num h (num i nv)
  have out := use (Force.comp u h) s (g M) (g v) b packet nm nv' (num h nb) sb' ((H.map i).map h)
  rw [Line.rename_comp]
  exact out

end Q5Bounds.Frontend.SetProof.Row.Rejection.Probe.Logic.Vac
end
