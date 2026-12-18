import Q5Bounds.Q5.Lower.Frontend.CodeRowUnaryArity

/-! # Opening the arity and its successor in the same weakening row -/
noncomputable section
namespace Q5Bounds.Frontend.SetProof.Row.Unary.Weaken
open Q5Bounds.Q5.Lower
open LaverWA0 VonNeumannArithmetic
open CodeInduction
open SetArithmetic (rename)
open Source.Forcing.Arithmetic.Test (numeralF)
open GraphKit (depth depth_and)
open Strong (Pf pad get carry fit ap extra)
open MP.Witness.Reach (Base)
open MP.Witness (into fork)
open Rejection.Probe (Parts Tester)
open Row.Rejection (lookupBase rootNum)
open MatrixEval.RejectPath.Unary (bad)
open Alignment (takeBoth)
open private Line.rename_num from Q5Bounds.Q5.Lower.Frontend.CodeLineTheory

variable {n m d : Nat} {Γ : List (HF.Formula n)} {Δ : List (HF.Formula m)}
  {f : Fin 17 → Fin n} {g : Fin 21 → Fin n} {c a q r y : Fin n}
  {Q : HF.Formula n}

open MP.Witness.Mismatch (indexMap)

open Source.Forcing.Arithmetic.Test (pairF)

theorem withArity (e : Force.extend g hypotheses Γ)
    (test : Tester bad Γ (g ∘ loc)) (sm : depth Q ≤ 2000)
    (body : ∀ {m : Nat} {Δ : List (HF.Formula m)} {k : Fin n → Fin m},
      Force.extend k Γ Δ → ∀ c,
      Parts Δ c (k (g (loc 10))) (k (g (loc 6))) →
      Pf Δ (successor c (k (g 1))) 0 → Pf Δ (rename k Q) d) :
    Pf Γ Q (max d (2^238+2^227)+2^230) := by
  have ext := Force.comp toRow e
  have hdr := carry ext Rejection.decoderHeader
  rw [indexMap] at hdr
  have num := MP.numMap ext rootNum
  obtain ⟨ch,pl,tag⟩ := lineParts
  refine pad (takeBoth (Q:=Q) (d:=max d (2^238+2^227)+8192) hdr
    ((MP.Witness.Mismatch.short ..).trans (by decide)) sm ?_) (by omega)
  intro Δ i nc pair
  let N := number (g (loc 10)).succ
  have j := Force.comp i (Force.addContext Δ N)
  have a : Parts (N :: Δ) 0 (g (loc 10)).succ (g (loc 6)).succ :=
    ⟨(extra N nc).arithmetic, AddSeed.get List.mem_cons_self, (extra N pair).arithmetic⟩
  have b := Force.comp e j
  have h := arity (Force.comp ext j) (test.map j) (MP.Tag.mapLit (f:=Fin.succ ∘ g) b tag)
    a (ch.map b) (pl.map b)
  let S := successor 0 (g 1).succ
  have v := Force.addContext (N::Δ) S
  have w := body (Force.comp j v) 0 (a.map v) (get List.mem_cons_self)
  have arm : Pf (N :: Δ) (S.imp (rename Fin.succ Q)) (d+2) := by
    refine w.impI.enlarge (max_le le_rfl (fit ?_)) le_rfl
    rw [depth,GraphKit.depth_rename]
    have ss : depth S = 7 := rfl
    omega
  exact pad ((ap arm h).inlineProof (MP.numMap i num)) (by omega)

end Q5Bounds.Frontend.SetProof.Row.Unary.Weaken
end
