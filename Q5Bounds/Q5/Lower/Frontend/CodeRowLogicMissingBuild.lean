import Q5Bounds.Q5.Lower.Frontend.CodeRowLogicMissingGuard
import Q5Bounds.Q5.Lower.Frontend.CodeRowLogicSpecialBuild
import Q5Bounds.Q5.Lower.Frontend.CodeRowLogicFunding

/-! # Constructing the four scanner witnesses before the search

The semantic comparison set is separated on l. Its arithmetic code uses
the product v, while the scanner wants c = v + 1. Taking the maximum of
r, l, c, M after this successor step protects all four slots through a
later invocation of the scanner.
-/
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
open Alignment (Compressed code)
open private Line.rename_comp from Q5Bounds.Q5.Lower.Frontend.CodeLineTheory
open private renameId from Q5Bounds.Q5.Lower.Frontend.CodeSetBlock
variable {n d : Nat} {Γ : List (HF.Formula n)} {q : HF.Formula n}
  {U T D r l c b s : Fin n} {insert : Bool}

theorem withPacket (A : Base Γ) (nr : AddSeed.Pf Γ (number r) 0)
    (nl : AddSeed.Pf Γ (number l) 0) (nc : AddSeed.Pf Γ (number c) 0)
    (nb : AddSeed.Pf Γ (number b) 0) (sz : depth q ≤ 2^245)
    (use : ∀ {Δ : List (HF.Formula n)}, Force.extend id Γ Δ → ∀ s,
      Packet Δ s r l c b → Pf Δ q d) :
    Pf Γ q (d+24000) := by
  let xs := [r,l,c,b]
  have nums : ∀ x ∈ xs, AddSeed.Pf Γ (number x) 0 := by
    intro x h
    simp only [xs,List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl | rfl | rfl <;> assumption
  refine Trail.maximum A xs nr nums sz ?_
  intro Δ e s ns bound
  have make : ∀ x ∈ xs, Entry Δ s x := by
    intro x hx
    exact ⟨AddSeed.pad (num e (nums x hx)) (by decide),
      AddSeed.pad (bound x hx) (by change 2^223 * 4 + 4 ≤ 2^227; decide)⟩
  exact use e s ⟨ns,make _ (by simp [xs]), make _ (by simp [xs]),
    make _ (by simp [xs]),make _ (by simp [xs])⟩

theorem build (A : Base Γ) (G : Ground Γ U) (fees : Paid Γ additional)
    (nr : AddSeed.Pf Γ (number r) 0) (nl : AddSeed.Pf Γ (number l) 0)
    (T D x : Fin n) (sz : depth q ≤ 2^245)
    (use : ∀ {m : Nat} {Δ : List (HF.Formula m)} {g : Fin n → Fin m},
      Force.extend g Γ Δ → ∀ s M v c, Packet Δ s (g r) (g l) c M →
      AddSeed.Pf Δ (number M) 0 → AddSeed.Pf Δ (number v) 0 →
      AddSeed.Pf Δ (number c) 0 → AddSeed.Pf Δ (successor v c) 0 →
      Compressed Δ insert (g U) (g T) (g D) (g x) (g l) M v → Pf Δ (rename g q) d) :
    Pf Γ q (max (d+25000) (2^232+2^230)+10100) := by
  have test : code insert ∈ additional := by cases insert <;> simp [additional]
  refine Alignment.withCompressed (d:=d+25000) A G
    (fees.tests _ (by simp [additional])) (fees.tests _ (by simp [additional]))
    (fees.tests _ test) (AddSeed.pad nl (by decide)) T D x sz ?_
  intro m Δ f e M v nM nv H
  have sz' : depth (rename f q) ≤ 2^245 := by rw [depth_rename]; exact sz
  refine Trail.nextNumber (d:=d+24000) (A.map e) nv sz' ?_
  intro k Θ g i c nc sc
  have j := Force.comp e i
  refine withPacket (A.map j) (num j nr) (num j nl) nc (num i nM)
    (by rw [depth_rename];exact sz') ?_
  intro Ξ h s packet
  have v' := Force.comp j h
  have sc' := DecoderArithmetic.Values.carry h sc
  rw [renameId] at sc'
  have nm := num h (num i nM)
  have nv' := num h (num i nv)
  have z := use v' s (g M) (g v) c packet nm nv'
    (num h nc) sc' ((H.map i).map h)
  rw [Line.rename_comp]
  exact z

end Q5Bounds.Frontend.SetProof.Row.Rejection.Probe.Logic.Special.Counter
end
