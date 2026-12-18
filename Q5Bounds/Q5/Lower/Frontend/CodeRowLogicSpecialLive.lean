import Q5Bounds.Q5.Lower.Frontend.CodeRowTermTable
import Q5Bounds.Q5.Lower.Frontend.CodeRowDecoderStack

/-! # The actual result of term lookup gives a live assignment extension

Open the history that witnesses the original reading. Its last step
includes membership of the result in the region even in the fallback
case. The extension is chosen after the value is known.
-/
noncomputable section
namespace Q5Bounds.Frontend.SetProof.Row.Rejection.Term
open Q5Bounds.Q5.Lower
open Q5Bounds.Choice.SetForcing.Certificate (tripleF)
open LaverWA0 VonNeumannArithmetic
open CodeInduction
open SetArithmetic (rename two)
open GraphKit (depth depth_and depth_ex)
open Strong (Pf pad get ap extra fit room carry)
open GuardRewrite.Lookup (original originalDepth originalStepDepth tripleDepth)
open HistoryAgreement.Graph (Ground within)
open private Rejection.chooseStack from Q5Bounds.Q5.Lower.Frontend.CodeRowDecoderStack
variable {n m d : Nat} {Γ : List (HF.Formula n)} {U T σ i x : Fin n}
  {p : HF.Formula n}

theorem outputLive (h : Pf Γ (rename (two U T) Line.termsF) 8192)
    (live : Pf Γ (.mem σ U) 8192) (ni : Pf Γ (number i) 512)
    (v : Pf Γ (tripleF T i σ x) 0) : Pf Γ (.mem x U) 8500 := by
  have a := extracted h live ni x
  have b := a.left (fit (by
    simp only [depth_and,depth,tripleDepth,originalDepth]
    decide))
  have t := ap b v
  let P := andF (original.historyF U.succ σ.succ 0 i.succ)
    (original.formula U.succ σ.succ 0 i.succ x.succ)
  have s : depth (ex P) ≤ 4000 := (originalDepth U σ i x).le.trans (by decide)
  have k : depth P ≤ 4000 := by rw [depth_ex] at s; omega
  have u : Pf (P :: Γ.map (rename Fin.succ)) P 0 := get List.mem_cons_self
  have w : Pf (P :: Γ.map (rename Fin.succ)) (.mem x.succ U.succ) 48 :=
    (u.right (fit k)).left (fit ((originalStepDepth ..).le.trans (by decide)))
  exact pad (t.exE (p:=P) (q:=.mem x U) w (room s) (of_decide_eq_true rfl)) (by decide)

theorem atExtension (G : Ground Γ U) (live : Pf Γ (.mem σ U) 8192)
    (ux : Pf Γ (.mem x U) 8500) (sm : depth p ≤ 2000)
    (body : ∀ {m : Nat} {Δ : List (HF.Formula m)} {f : Fin n → Fin m},
      Force.extend f Γ Δ → ∀ τ, Pf Δ (.mem (f x) (f U)) 0 →
      Pf Δ (ordered (f x) (f σ) τ) 24 → Pf Δ (.mem τ (f U)) 24 →
      Pf Δ (rename f p) d) : Pf Γ p (max d 8193 + 9000) := by
  let B := HF.Formula.mem x U
  let P := andF (.mem 0 U.succ) (ordered x.succ σ.succ 0)
  let Δ := B :: Γ
  have j := Force.addContext Γ B
  have h : Pf Δ B 0 := get List.mem_cons_self
  have e := Rejection.chooseStack (G.map j) (extra B live) h
  have k := Strong.bind Δ P
  have t : Pf (P :: Δ.map (rename Fin.succ)) P 0 := get List.mem_cons_self
  have a := body (Force.comp j k) 0 (carry k h)
    (t.right (of_decide_eq_true rfl)) (t.left (of_decide_eq_true rfl))
  have b := e.exE (p:=P) (q:=p) a (of_decide_eq_true rfl) (room (sm.trans (by decide)))
  exact pad (b.inlineProof ux) (by omega)

end Q5Bounds.Frontend.SetProof.Row.Rejection.Term
end
