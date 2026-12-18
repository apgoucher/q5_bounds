import Q5Bounds.Q5.Lower.Frontend.CodeRowLogicMissingSpan
import Q5Bounds.Q5.Lower.Frontend.CodeRowLogicMissingBuild

/-! # Evaluating the address and modulus at the missing row -/
noncomputable section
namespace Q5Bounds.Frontend.SetProof.Row.Rejection.Probe.Logic.Special.Counter
open Q5Bounds.Q5.Lower
open LaverWA0 VonNeumannArithmetic
open CodeInduction
open GraphKit (depth depth_rename)
open MP.Witness.Reach (Base)
open HistoryAgreement.Graph (Ground)
open SetArithmetic (rename)
open Strong (Pf pad)
open DecoderArithmetic.Values (num)
open Source.Forcing.Arithmetic.Test (numeralF pairF)
open GraphKit (depth_and depth_ex)
open Strong (get fit room extra)
open private Line.rename_pair Line.rename_plus Line.rename_num
  from Q5Bounds.Q5.Lower.Frontend.CodeLineTheory
open Alignment (Address)
open MP.Witness.Reach.Pure (Mod)
open Source.Forcing.Arithmetic (prodF)
open private Counter.binary from Q5Bounds.Q5.Lower.Frontend.CodeRowLogicMissingValues
open private DecoderArithmetic.Unpair.prodDepth from Q5Bounds.Q5.Lower.Frontend.CodeDecoderUnpairIntro
open private Line.rename_comp from Q5Bounds.Q5.Lower.Frontend.CodeLineTheory
open private renameId from Q5Bounds.Q5.Lower.Frontend.CodeSetBlock
variable {n d : Nat} {Γ : List (HF.Formula n)} {q : HF.Formula n}
  {U T D r l c b s : Fin n} {insert : Bool}

variable {x y z : Fin n}

variable {m : Nat} {Δ : List (HF.Formula m)} {g : Fin n → Fin m}

variable {M i t : Fin n} {k : Nat}

theorem factorAt (A : Base Γ) (nm : AddSeed.Pf Γ (number M) 512)
    (ni : AddSeed.Pf Γ (number i) 0)
    (use : ∀ {m : Nat} {Δ : List (HF.Formula m)} {g : Fin n → Fin m},
      Force.extend g Γ Δ → ∀ s u B, Mod Δ (g M) (g i) s u B → Pf Δ .bot d) :
    Pf Γ .bot (d+5300) := by
  refine Trail.nextNumber (Q:=.bot) (d:=d+4300) A ni (of_decide_eq_true rfl) ?_
  intro m Θ f e s ns step
  have h : AddSeed.Pf Θ (ex (andF (number 0) (prodF (f M).succ s.succ 0))) 3000 :=
    AddSeed.pad ((A.map e).facts.data.mulAt (num e nm) (AddSeed.pad ns (by decide))) (by decide)
  refine Counter.binary (d:=d+1000) h (by rw [DecoderArithmetic.Unpair.prodDepth]; decide) ?_
  intro Ξ j nu mul
  have a := Force.comp e j
  refine Trail.nextNumber (Q:=.bot) (d:=d) (A.map a) nu (of_decide_eq_true rfl) ?_
  intro t Φ g i' B _ ss
  have v := Force.comp a i'
  have w := Force.comp j i'
  have d₀ := DecoderArithmetic.Values.succMap w step
  have d₁ := DecoderArithmetic.Unpair.prodMap i' mul
  exact use v (g s.succ) (g 0) B ⟨AddSeed.pad (num v ni) (by decide),d₀,d₁,ss⟩

theorem locate (A : Base Γ) (nm : AddSeed.Pf Γ (number M) 512)
    (nt : AddSeed.Pf Γ (number t) 512) (tag : AddSeed.Pf Γ (numeralF t k) 24)
    (nz : AddSeed.Pf Γ (number z) 512)
    (nx : AddSeed.Pf Γ (number x) 512) (ny : AddSeed.Pf Γ (number y) 512)
    (use : ∀ {m : Nat} {Δ : List (HF.Formula m)} {g : Fin n → Fin m},
      Force.extend g Γ Δ → ∀ i r w s u B,
      Address Δ k i (g z) (g x) (g y) (g t) r w → Mod Δ (g M) i s u B →
      Pf Δ .bot d) : Pf Γ .bot (d+15200) := by
  refine join (d:=d+11900) A nx ny ?_
  intro Θ e nw pw
  refine join (d:=d+8600) (A.map e) (num e nz) (AddSeed.pad nw (by decide)) ?_
  intro Ξ j nr pr
  have a := Force.comp e j
  refine join (d:=d+5300) (A.map a) (num a nt) (AddSeed.pad nr (by decide)) ?_
  intro Φ l ni pi
  have v := Force.comp a l
  refine factorAt (A.map v) (num v nm) ni ?_
  intro m Δ g i s u B md
  have r := Force.comp v i
  have h := Force.comp l i
  have k₁ := Force.comp j h
  have tg := DecoderArithmetic.Values.carry r tag
  have outer := DecoderArithmetic.Values.carry i pi
  have mid := DecoderArithmetic.Values.carry h pr
  have inner := DecoderArithmetic.Values.carry k₁ pw
  rw [Line.rename_num] at tg
  rw [Line.rename_pair] at outer mid inner
  exact use r (g 0) (g 1) (g 2) s u B
    ⟨tg.enlarge (by decide) le_rfl,outer.enlarge (by decide) (by decide),
      mid.enlarge (by decide) (by decide),inner.enlarge (by decide) (by decide)⟩ md

end Q5Bounds.Frontend.SetProof.Row.Rejection.Probe.Logic.Special.Counter
end
