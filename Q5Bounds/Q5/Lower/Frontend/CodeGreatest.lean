import Q5Bounds.Q5.Lower.Frontend.CodeGreatestEquation
import Q5Bounds.Q5.Lower.Frontend.CodeSetTheory

/-! # Greatest fixed points by two instances of Separation

For a template P(z,G,σ) let B(G,z) mean z ∈ M ∧ P(z,G,σ).
Given a deduction of monotonicity, `derive` constructs a set J satisfying
z ∈ J ↔ B(J,z) and containing each G for which z ∈ G implies B(G,z).
Use `install` to put both Separation instances into the background.
Use `openWith` to work under a fresh J, `atCode` for its equation and
`coinduct` for its maximality. No positivity or semantic truth oracle
for P is needed.
-/
noncomputable section
namespace Q5Bounds.Frontend.SetProof.Greatest
open Q5Bounds.Q5.Lower
open LaverWA0 VonNeumannArithmetic
open CodeInduction
open Force (Pf K get ap pad carry)
open SetArithmetic (rename)
open GraphKit (depth depth_and depth_ex depth_rename)
open Order.Compose (iffF)
open private Line.rename_and Line.rename_ex Line.rename_comp
  from Q5Bounds.Q5.Lower.Frontend.CodeLineTheory

variable {n m k d e : Nat} {Γ : List (HF.Formula n)} {Δ : List (HF.Formula m)}
    {P : HF.Formula (k+2)} {σ : Fin k → Fin n} {M G H J D x : Fin n}
    {f : Fin n → Fin m}

theorem install {Ω : List (HF.Formula 1)} (b : Background Ω)
    (a : k ≤ 8) (s : depth P ≤ 990) :
    Background (closedAtInput (PathSeparate.sepF P) ::
      closedAtInput (PathSeparate.sepF (envelope P)) :: Ω) := by
  have u := PathSeparate.sepAtSetup (envelope P) (by omega) (by rw [depEnvelope]; omega)
  have v := PathSeparate.sepAtSetup P (by omega) (s.trans (by decide))
  exact (b.consClosed u (by decide) (by decide)).consClosed v (by decide) (by decide)

theorem derive (a : k ≤ 8) (s : depth P ≤ 990)
    (lo : Order.closed n (PathSeparate.sepF P) ∈ Γ)
    (hi : Order.closed n (PathSeparate.sepF (envelope P)) ∈ Γ)
    (mon : Pf Γ (monotone P σ M) d) :
    Pf Γ (existsGreatest P σ M) (d+330) := by
  have sep := separate a (by rw [depEnvelope]; omega) hi σ M M
  have cap : price (existsGreatest P σ M) + 64 ≤ K := by
    rw [price,existsGreatest,depth_ex,depPacket]; unfold K; omega
  apply pad (sep.exE (e:=d+282) (q:=existsGreatest P σ M) ?_ ?_ cap) (by omega)
  · have i := Order.added (defines (envelope P) (lift σ) M.succ M.succ 0) Γ
    have u := carry i mon
    rw [renMonotone] at u
    have z := i _ lo
    rw [Order.closed,Line.rename_comp,
      show Fin.succ ∘ (Fin.elim0 : Fin 0 → Fin n) = Fin.elim0 from funext fun r => r.elim0] at z
    have v := build a s z (J:=0) (get List.mem_cons_self) u
    apply v.exFresh
    exact le_trans (Nat.le_add_right _ 64) cap
  · rw [price,depth_ex,depDefines,depEnvelope]; unfold K; omega

theorem openWith {Q : HF.Formula n} (s : depth P ≤ 990)
    (out : price Q + 64 ≤ K) (h : Pf Γ (existsGreatest P σ M) d)
    (body : Pf (packet P (lift σ) M.succ 0 :: Γ.map (rename Fin.succ))
      (rename Fin.succ Q) e) : Pf Γ Q (max d e + 48) := by
  apply h.exE body _ out
  rw [price,depth_ex,depPacket]; unfold K; omega

theorem atCode (s : depth P ≤ 990) (h : Pf Γ (packet P σ M J) d)
    (x : Fin n) : Pf Γ (iffF (.mem x J) (step P σ M J x)) (d+26) := by
  have room : price (packet P σ M J) ≤ K := by rw [price,depPacket]; unfold K; omega
  exact atPoint (s.trans (by decide)) (h.left room) x

theorem coinduct (s : depth P ≤ 990) (h : Pf Γ (packet P σ M J) d)
    (p : Pf Γ (post P σ M G) e) : Pf Γ (sub G J) (max (d+26) e + 1) := by
  have room : price (packet P σ M J) ≤ K := by rw [price,depPacket]; unfold K; omega
  exact ap (maximalAt (s.trans (by decide)) (h.right room) G) p
end Q5Bounds.Frontend.SetProof.Greatest
end
