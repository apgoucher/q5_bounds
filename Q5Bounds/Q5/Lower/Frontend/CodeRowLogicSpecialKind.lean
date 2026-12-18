import Q5Bounds.Q5.Lower.Frontend.CodeRowLogicSpecialReport

/-! # Choosing a bounded kind code by descending the actual tag -/
noncomputable section
namespace Q5Bounds.Frontend.SetProof.Row.Rejection.Probe.Logic.Special
open Q5Bounds.Q5.Lower
open Q5Bounds.Choice.SetForcing.Certificate (tripleF)
open LaverWA0 VonNeumannArithmetic
open CodeInduction
open SetArithmetic (rename)
open GraphKit (depth depth_and depth_ex depth_rename)
open Strong (Pf pad get ap extra fit room carry)
open HistoryAgreement.Graph (Ground)
open DecoderArithmetic (Build done)
open Source.Forcing.Arithmetic.Test (numeralF)
open Children (up bindSlots)
open MP (sat satDepth satMap)
open Recognize (site)
open MatrixEval.RejectPath (Pattern)
open private Line.rename_ex Line.rename_and Line.rename_comp
  from Q5Bounds.Q5.Lower.Frontend.CodeLineTheory
variable {n m d j : Nat} {Γ : List (HF.Formula n)}
  {U D T σ τ x y a l v : Fin n} {f : Fin 17 → Fin n}
open MatrixEval (P E)
open MatrixEval.RejectPath
open MP.Witness.Reach (Base)
open Trail (Fits Stage Small)
open Calc (Tree)
variable {L Z l' M c t r u o : Fin n}
variable {b z w : Fin n}

open private renameId from Q5Bounds.Q5.Lower.Frontend.CodeSetBlock
open DecoderArithmetic
variable {k : Nat} {q : HF.Formula n}

private theorem predecessor (A : Base Γ) (sj : j+1 ≤ 31)
    (nl : AddSeed.Pf Γ (number L) 0) (bound : AddSeed.Pf Γ (.mem t L) 0)
    (tag : Pf Γ (numeralF t (j+1)) 0) (sq : depth q ≤ 2^245)
    (body : ∀ {m : Nat} {Δ : List (HF.Formula m)} {g : Fin n → Fin m},
      Force.extend g Γ Δ → ∀ o, AddSeed.Pf Δ (.mem o (g L)) 0 →
      Pf Δ (numeralF o j) 0 → Pf Δ (rename g q) d) :
    Pf Γ q (d + 100000) := by
  let P := andF (numeralF 0 j) (successor 0 t.succ)
  let Δ := P :: Γ.map (rename Fin.succ)
  have h : AddSeed.Pf Δ P 0 := AddSeed.get List.mem_cons_self
  have s := literalSizeAll t (j+1)
  rw [numeralF,depth_ex] at s
  have k : price P ≤ AddSeed.K := Values.fit (by unfold P; omega)
  have e := Values.bind Γ P
  have B := (A.map e).facts
  have p := AddAdvance.selfMember B.data.basis.env
    (AddSeed.pad (h.right k) (by decide))
  have num := literalNumber A.facts sj tag.arithmetic
  let J := HF.Formula.mem 0 t.succ
  let N := number t.succ
  let R := HF.Formula.mem 0 L.succ
  let u := Force.comp e (Force.comp (Force.addContext Δ J) (Force.addContext (J :: Δ) N))
  have F := (A.map u).facts
  have below : AddSeed.Pf (N :: J :: Δ) R 65536 :=
    Difference.trans (y:=t.succ) F.data F.difference (AddSeed.get List.mem_cons_self)
      (AddSeed.pad (Values.num u nl) (by decide)) (AddSeed.get (.tail _ List.mem_cons_self))
      (AddSeed.pad (Values.carry u bound) (by decide))
  have m := (below.inlineProof (AddSeed.extra J (Values.num e num))).inlineProof p
  let T := numeralF (0 : Fin (n+1)) j
  let a := Force.comp e (Force.comp (Force.addContext Δ R) (Force.addContext (R :: Δ) T))
  have step := body (g:=Fin.succ) a 0 (AddSeed.get (.tail _ List.mem_cons_self)) (get List.mem_cons_self)
  have k1 := step.inlineProof (extra R ((h.left k).enlarge (show AddSeed.K ≤ Strong.K by decide) le_rfl))
  have k2 := k1.inlineProof (m.enlarge (show AddSeed.K ≤ Strong.K by decide) le_rfl)
  rw [numeralF] at tag
  exact pad (tag.exE (p:=P) (q:=q) k2 (room (by rw [depth_ex]; unfold P; omega))
    (by unfold price Strong.K; omega)) (by omega)

theorem atKind (A : Base Γ) (small : k ≤ j) (sj : j ≤ 31)
    (nl : AddSeed.Pf Γ (number L) 0) (bound : AddSeed.Pf Γ (.mem t L) 0)
    (tag : Pf Γ (numeralF t j) 0) (sq : depth q ≤ 2^245)
    (body : ∀ {m : Nat} {Δ : List (HF.Formula m)} {g : Fin n → Fin m},
      Force.extend g Γ Δ → ∀ o, AddSeed.Pf Δ (number o) 0 →
      AddSeed.Pf Δ (numeralF o k) 0 → Small Δ (g L) o (2^230) → Pf Δ (rename g q) d) :
    Pf Γ q (d + 2^230) := by
  suffices Pf Γ q (d + 100000*(j+1)) by exact pad this (by omega)
  induction j generalizing n
  case succ j ih =>
    by_cases s : k = j+1
    · subst k
      let N := number t
      let u := Force.addContext Γ N
      have r := smallOf (A.map u) (AddSeed.extra N nl) (AddSeed.get List.mem_cons_self)
        (AddSeed.extra N bound) (by decide)
      have h := body (g:=id) u t (AddSeed.get List.mem_cons_self)
        (AddSeed.extra N tag.arithmetic) r
      rw [renameId] at h
      have a := literalNumber A.facts sj tag.arithmetic
      exact pad (h.inlineProof (a.enlarge (show AddSeed.K ≤ Strong.K by decide) le_rfl)) (by omega)
    refine pad (predecessor (d:=d+100000*(j+1)) A sj nl bound tag sq ?_) (by omega)
    intro m Δ g e z b a
    refine ih (A.map e) (by omega) (by omega) (Values.num e nl) b a (by rw [depth_rename]; exact sq) ?_
    intro m' Δ' g' e' w nw lit r
    rw [Line.rename_comp]
    exact body (Force.comp e e') w nw lit r
  case zero =>
    have s : k = 0 := by omega
    subst k
    let N := number t
    let u := Force.addContext Γ N
    have r := smallOf (A.map u) (AddSeed.extra N nl) (AddSeed.get List.mem_cons_self)
      (AddSeed.extra N bound) (by decide)
    have h := body (g:=id) u t (AddSeed.get List.mem_cons_self)
      (AddSeed.extra N tag.arithmetic) r
    rw [renameId] at h
    have a := literalNumber A.facts sj tag.arithmetic
    exact pad (h.inlineProof (a.enlarge (show AddSeed.K ≤ Strong.K by decide) le_rfl)) (by omega)

end Q5Bounds.Frontend.SetProof.Row.Rejection.Probe.Logic.Special
end
