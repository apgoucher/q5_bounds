import Q5Bounds.Q5.Lower.Frontend.CodeRowLogicMultiple

/-! # Opening the positive common multiple in the working context -/
noncomputable section
namespace Q5Bounds.Frontend.SetProof.Row.Rejection.Probe.Logic.Finite
open Q5Bounds.Q5.Lower
open LaverWA0 VonNeumannArithmetic
open CodeInduction DecoderArithmetic
open MP.Witness.Reach (Base)
open MP.Witness.Reach.Pure (Div divIntro divSizeSmall rewriteMul)
open SetArithmetic (rename)
open GraphKit (depth depth_and depth_ex depth_rename)
open AddSeed (Pf pad get ap extra)
open Values (fit room carry bind)
open Source.Forcing.Arithmetic (prodF)
open private Line.rename_comp Line.rename_ex Line.rename_and Line.rename_number
  from Q5Bounds.Q5.Lower.Frontend.CodeLineTheory
variable {n m d e : Nat} {Γ : List (HF.Formula n)} {Δ : List (HF.Formula m)}
    {f : Fin n → Fin m} {p q : HF.Formula n}
    {M l i j x y z a b s u v : Fin n}

open HistoryAgreement.Graph (Ground)
variable {U : Fin n}

private theorem underPositive (h : Strong.Pf Γ (Nonzero M) 48) (sq : depth q ≤ 2^245)
    (body : ∀ {m : Nat} {Δ : List (HF.Formula m)} {g : Fin n → Fin m}, Force.extend g Γ Δ →
      ∀ z, Pf Δ (empty z) 0 → Pf Δ (.mem z (g M)) 0 → Strong.Pf Δ (rename g q) d) :
    Strong.Pf Γ q (d+100) := by
  let Z := empty (0 : Fin (n+1))
  let B := HF.Formula.mem 0 M.succ
  let P := andF Z B
  let Δ := P :: Γ.map (rename Fin.succ)
  have a := Force.comp (Strong.bind Γ P)
    (Force.comp (Force.addContext Δ Z) (Force.addContext (Z::Δ) B))
  have b := body a 0 (get (.tail _ List.mem_cons_self)) (get List.mem_cons_self)
  have u : Strong.Pf Δ P 0 := Strong.get List.mem_cons_self
  have r : price P ≤ Strong.K := of_decide_eq_true rfl
  have w := (b.inlineProof (Strong.extra Z (u.right r))).inlineProof (u.left r)
  exact Strong.pad (h.exE (p:=P) (q:=q) w (of_decide_eq_true rfl)
    (by unfold price Strong.K; omega)) (by omega)

theorem multipleAt (A : Base Γ) (G : Ground Γ U)
    (paid : Order.closed n (RawSeparate.sepF multipleTest) ∈ Γ)
    (nl : Strong.Pf Γ (number l) 512) (sq : depth q ≤ 2^245)
    (body : ∀ {m : Nat} {Δ : List (HF.Formula m)} {g : Fin n → Fin m}, Force.extend g Γ Δ →
      ∀ M z, Pf Δ (number M) 0 → Pf Δ (empty z) 0 → Pf Δ (.mem z M) 0 →
        Pf Δ (Common (g l) M) 0 → Strong.Pf Δ (rename g q) d) :
    Strong.Pf Γ q (max d (2^229)+256) := by
  let N := number (0 : Fin (n+1))
  let C := Common l.succ 0
  let W := andF (Nonzero 0) C
  let P := andF N W
  let Δ := P :: Γ.map (rename Fin.succ)
  have j := Force.comp (Strong.bind Γ P)
    (Force.comp (Force.addContext Δ N) (Force.addContext (N::Δ) C))
  have a : Strong.Pf Δ P 0 := Strong.get List.mem_cons_self
  have sm : depth C ≤ 220 := Common.size ..
  have sb : depth W ≤ 230 := by
    have := Nonzero.size (0 : Fin (n+1))
    rw [show W = andF (Nonzero 0) C by rfl,depth_and]
    omega
  have p : price P ≤ Strong.K := Strong.fit (by
    rw [show P = andF N W by rfl,depth_and,show depth N = 19 by rfl];omega)
  have w := a.right p
  have wr := Strong.fit (sb.trans (show 230 ≤ 4000 by decide))
  have t : Strong.Pf (C::N::Δ) (rename Fin.succ q) (d+100) := by
    refine underPositive (M:=0) (Strong.extra C (Strong.extra N (w.left wr)))
      (by rw [depth_rename]; exact sq) ?_
    intro r Θ f e z ez zm
    have nc : Pf (C::N::Δ) C 0 := get List.mem_cons_self
    have nn : Pf (C::N::Δ) N 0 := get (.tail _ List.mem_cons_self)
    have u := carry e nc
    unfold C at u
    rw [Common.map] at u
    rw [Line.rename_comp]
    exact body (Force.comp j e) (f 0) z (Values.num e nn) ez zm u
  have res := (t.inlineProof (Strong.extra N (w.right wr))).inlineProof (a.left p)
  exact Strong.pad ((multiple A G paid nl).exE (p:=P) (q:=q) res
    (Strong.room ((existsCommon.size ..).trans (by decide)))
    (by unfold price Strong.K; omega)) (by omega)

end Q5Bounds.Frontend.SetProof.Row.Rejection.Probe.Logic.Finite
end
