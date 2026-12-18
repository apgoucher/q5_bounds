import Q5Bounds.Q5.Lower.Frontend.CodeRowUnarySubstCompressed
import Q5Bounds.Q5.Lower.Frontend.CodeRowUnaryCounterPacket
import Q5Bounds.Q5.Lower.Frontend.CodeRowLogicMissingBuild

/-! # The compressed comparison table for free substitution

Separate the semantic rows at the chosen length. The arithmetic product
for the resulting subset supplies the data bits. Its successor is the
value stored in the scanner's register. The bound used by the tester
is a maximum of the four numbers actually passed to the scanner.
-/
noncomputable section
namespace Q5Bounds.Frontend.SetProof.Row.Rejection.Probe.One.Counter.Sub
open Q5Bounds.Q5.Lower
open LaverWA0 VonNeumannArithmetic
open CodeInduction
open GraphKit (depth depth_rename)
open MP.Witness.Reach (Base)
open HistoryAgreement.Graph (Ground)
open SetArithmetic (rename)
open Strong (Pf pad carry get room)
open DecoderArithmetic
open DecoderArithmetic.Values (num)
open Row.Unary.Subst.Finite (Compressed code codeSize)
open Logic (Paid)
open private Line.rename_comp from Q5Bounds.Q5.Lower.Frontend.CodeLineTheory
open private renameId from Q5Bounds.Q5.Lower.Frontend.CodeSetBlock
variable {n d : Nat} {Γ : List (HF.Formula n)} {q : HF.Formula n}
  {U T D r l c b s : Fin n} {N W x : Fin n}
open Source.Forcing.Arithmetic.Test (pairF)
open private Line.rename_pair from Q5Bounds.Q5.Lower.Frontend.CodeLineTheory

theorem withCompressed (A : Base Γ) (G : Ground Γ U)
    (pay₁ : Order.closed n (RawSeparate.sepF Logic.Finite.multipleTest) ∈ Γ)
    (pay₂ : Order.closed n (RawSeparate.sepF Logic.Finite.productTest) ∈ Γ)
    (pay₃ : Order.closed n (RawSeparate.sepF code) ∈ Γ)
    (nl : AddSeed.Pf Γ (number l) 512) (T D : Fin n) (pr : AddSeed.Pf Γ (pairF N W x) 0)
    (sq : depth q ≤ 2^245)
    (body : ∀ {m : Nat} {Δ : List (HF.Formula m)} {f : Fin n → Fin m}, Force.extend f Γ Δ →
      ∀ M v, AddSeed.Pf Δ (number M) 0 → AddSeed.Pf Δ (number v) 0 →
        Compressed Δ (f U) (f T) (f D) (f N) (f W) (f l) M v → Pf Δ (rename f q) d) :
    Pf Γ q (max d (2^232+2^230)+10100) := by
  let σ := Source.Forcing.Decoder.four U T D x
  let P := Strong.law code l.succ 0 (Fin.succ ∘ σ)
  let Θ := P :: Γ.map (rename Fin.succ)
  let j := Strong.bind Γ P
  have small := codeSize.trans (show 210 ≤ 1000 by decide)
  have y := Strong.separate pay₃ small l σ
  have result : Pf Θ (rename Fin.succ q) (max d (2^232+2^230)+10000) := by
    refine Logic.Finite.build (d:=d) (A.map j) (G.map j) (Values.closedMap j pay₁)
      (Values.closedMap j pay₂) (Values.num j nl) 0 (by rw [depth_rename];exact sq) ?_
    intro m Δ g e M v nm nv s
    have t := carry e (get (Γ:=Θ) (p:=P) (d:=0) List.mem_cons_self)
    unfold P σ at t
    rw [Strong.renameLaw,
       Source.Forcing.Decoder.four_map,Source.Forcing.Decoder.four_map] at t
    rw [Line.rename_comp]
    have pr' := Values.carry (Force.comp j e) pr
    rw [Line.rename_pair] at pr'
    exact body (Force.comp j e) M v nm nv ⟨g x.succ,g 0,pr',t,s⟩
  exact pad (y.exE (p:=P) (q:=q) result
    (room ((Strong.subsetSize small l σ).trans (by decide)))
    (by unfold price Strong.K; omega)) (by omega)

theorem build (A : Base Γ) (G : Ground Γ U) (fees : Paid Γ additional)
    (nr : AddSeed.Pf Γ (number r) 0) (nl : AddSeed.Pf Γ (number l) 0)
    (T D : Fin n) (pr : AddSeed.Pf Γ (pairF N W x) 0) (sz : depth q ≤ 2^245)
    (use : ∀ {m : Nat} {Δ : List (HF.Formula m)} {g : Fin n → Fin m},
      Force.extend g Γ Δ → ∀ s M v c, Packet Δ s (g r) (g l) c M →
      AddSeed.Pf Δ (number M) 0 → AddSeed.Pf Δ (number v) 0 →
      AddSeed.Pf Δ (number c) 0 → AddSeed.Pf Δ (successor v c) 0 →
      Compressed Δ (g U) (g T) (g D) (g N) (g W) (g l) M v → Pf Δ (rename g q) d) :
    Pf Γ q (max (d+25000) (2^232+2^230)+10100) := by
  have test : code ∈ additional := by simp [additional]
  refine withCompressed (d:=d+25000) A G
    (fees.tests _ (by simp [additional])) (fees.tests _ (by simp [additional]))
    (fees.tests _ test) (AddSeed.pad nl (by decide)) T D pr sz ?_
  intro m Δ f e M v nM nv H
  have sz' : depth (rename f q) ≤ 2^245 := by rw [depth_rename]; exact sz
  refine Trail.nextNumber (d:=d+24000) (A.map e) nv sz' ?_
  intro k Θ g i c nc sc
  have j := Force.comp e i
  refine Logic.Special.Counter.withPacket (A.map j) (num j nr) (num j nl) nc (num i nM)
    (by rw [depth_rename];exact sz') ?_
  intro Ξ h s packet
  have v' := Force.comp j h
  have sc' := DecoderArithmetic.Values.carry h sc
  rw [renameId] at sc'
  have nm := num h (num i nM)
  have nv' := num h (num i nv)
  have z := use v' s (g M) (g v) c
    ⟨packet.index,packet.radius,packet.length,packet.value,packet.modulus⟩ nm nv'
    (num h nc) sc' ((H.map i).map h)
  rw [Line.rename_comp]
  exact z

end Q5Bounds.Frontend.SetProof.Row.Rejection.Probe.One.Counter.Sub
end
