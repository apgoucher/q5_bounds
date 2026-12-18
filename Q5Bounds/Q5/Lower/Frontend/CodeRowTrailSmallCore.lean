import Q5Bounds.Q5.Lower.Frontend.CodeRowReportReverse
import Q5Bounds.Q5.Lower.Frontend.CodeRowTrailLimit
import Q5Bounds.Q5.Lower.Frontend.CodeRowTrailNative

/-! # The search bound descends through a pair

A pair dominates each operand weakly. Combine this with strict
membership of the pair in the search limit and translate back to
the two actual guards of the bounded search. -/

noncomputable section
namespace Q5Bounds.Frontend.SetProof.Row.Rejection.Trail
open Q5Bounds.Q5.Lower
open LaverWA0 VonNeumannArithmetic
open CodeInduction DecoderArithmetic
open Source.Forcing.Arithmetic.Test (pairF)
open MP.Witness.Reach (Base)
open SetArithmetic (rename)
open GraphKit (depth depth_ex depth_and)
variable {n d e : Nat} {Γ : List (HF.Formula n)} {L i x y z h k v r : Fin n}

open AddSeed (Pf get pad extra)

private theorem emitLt (A : Base Γ) (nx : Pf Γ (number x) 512)
    (nl : Pf Γ (number L) 512) (lt : Pf Γ (.mem x L) d) :
    Pf Γ (Probe.ltAt x L) (d+2^220) := by
  let P := HF.Formula.mem x L
  have u := Probe.ltFrom (A.facts.map (Force.addContext Γ P))
    (extra P nx) (extra P nl) (get List.mem_cons_self)
  exact u.inlineProof lt

private theorem parts (A : Base Γ) (nL : Pf Γ (number L) 512)
    (nx : Pf Γ (number x) 512) (ny : Pf Γ (number y) 512)
    (nz : Pf Γ (number z) 512) (s : Pf Γ (Probe.ltAt z L) 0) (p : Pf Γ (pairF x y z) 48) :
    Pf Γ (Probe.ltAt x L) (2^224) ∧ Pf Γ (Probe.ltAt y L) (2^224) := by
  have h := Commutative.pair A.facts ny p
  have z' := Probe.ltTo A.facts s
  have u := MP.Strict.weakStrict A.facts nz nL h.1 z'
  have v := MP.Strict.weakStrict A.facts nz nL h.2 z'
  exact ⟨pad (emitLt A nx nL u) (by decide),pad (emitLt A ny nL v) (by decide)⟩

theorem pairSmall (A : Base Γ) (nL : Pf Γ (number L) 0) (sz : Small Γ L z d)
    (nx : Strong.Pf Γ (number x) 0) (p : Strong.Pf Γ (pairF x y z) e) :
    Small Γ L x (max d e+2^225) ∧ Small Γ L y (max d e+2^225) := by
  let rows := [number x,number z,Probe.ltAt z L,pairF x y z]
  let Δ := rows ++ Γ
  have i : Force.extend id Γ Δ :=
    fun q h => List.mem_append_right _ (Force.sameContext Γ q h)
  have supply : ∀ q ∈ Δ, Strong.Pf Γ q (max d e) := by
    simp only [Δ,rows,List.cons_append,List.nil_append,List.forall_mem_cons]
    exact ⟨Strong.pad nx (by omega),Strong.pad sz.num (by omega),Strong.pad sz.lt (by omega),
      Strong.pad p (by omega),fun _ h => Strong.get h⟩
  have g : Pf Δ (pairF x y z) 48 :=
    get (.tail _ (.tail _ (.tail _ List.mem_cons_self)))
  have ny := MP.Strict.rightGuard g
  let Q := number y
  have nxt := A.map (Force.comp i (Force.addContext Δ Q))
  have h := parts (L:=L) (x:=x) (y:=y) (z:=z) nxt
    (pad (Values.num (Force.comp i (Force.addContext Δ Q)) nL) (by decide))
    (get (.tail _ List.mem_cons_self)) (get List.mem_cons_self)
    (get (.tail _ (.tail _ List.mem_cons_self)))
    (get (.tail _ (.tail _ (.tail _ List.mem_cons_self)))) (extra Q g)
  have k : AddSeed.K ≤ Strong.K := by decide
  exact ⟨⟨Strong.pad nx (by omega), Strong.pad ((h.1.inlineProof ny).supplyAll k supply) (by omega)⟩,
    ⟨Strong.pad (ny.supplyAll k supply) (by omega),
      Strong.pad ((h.2.inlineProof ny).supplyAll k supply) (by omega)⟩⟩

theorem Small.raise {a : Fin n} (s : Small Γ L a d) (le : d ≤ e) : Small Γ L a e :=
  ⟨Strong.pad s.num le,Strong.pad s.lt le⟩

end Q5Bounds.Frontend.SetProof.Row.Rejection.Trail
end
