import Q5Bounds.Q5.Lower.Frontend.CodeSiteTagTruth
import Q5Bounds.Q5.Lower.Frontend.CodeRowDecoderStack

/-! # One universally quantified pure formula

Each live argument admits an ordered stack extension. In the other
direction the supplied stack need not be the extension chosen by that
existence proof, so the body is checked with the actual ordered pair. -/
noncomputable section
namespace Q5Bounds.Frontend.SetProof.Prepared.Tag
open Q5Bounds.Q5.Lower
open LaverWA0 VonNeumannArithmetic
open CodeInduction Row.Rejection
open GraphKit (depth depth_rename depth_and)
open Strong (Pf K fit pad carry get extra ap)
open SetArithmetic (rename)
open GuardRewrite (Bi rank)
open Row.MP (sat satDepth)
open Source.Forcing.Arithmetic.Test (pairF numeralF)
open HistoryAgreement.Graph (Ground)
open private Row.Rejection.chooseStack from Q5Bounds.Q5.Lower.Frontend.CodeRowDecoderStack
variable {n k d e : Nat} {Γ : List (HF.Formula n)}
  {s : Fin 6 → Fin n} {G : HF.Formula 1}
  {a h t x y z U D σ : Fin n} {Λ : List (HF.Formula 0)}

private def across (h σ : Fin n) (p : HF.Formula n) : HF.Formula n :=
  .all (.imp (ordered h.succ σ.succ 0) (rename Fin.succ p))

private theorem acrossSize (h σ : Fin n) {p : HF.Formula n} (small : depth p ≤ 1024) :
    depth (across h σ p) ≤ 1050 := by
  rw [across,depth,depth,DecoderLookup.orderedDepth,depth_rename]
  omega

private theorem remove (G : Ground Γ U) (live : Pf Γ (.mem σ U) 0)
    (arg : Pf Γ (.mem h U) 0) {p : HF.Formula n} (sm : depth p ≤ 1024) :
    Bi Γ (across h σ p) p K 10000 := by
  let b := across h σ p
  let R := ordered h.succ σ.succ 0
  let P := andF (.mem 0 U.succ) R
  have sz := acrossSize h σ sm
  have x : Pf (b :: Γ) b 0 := get List.mem_cons_self
  have un : Pf ((b :: Γ).map (rename Fin.succ)) (R.imp (rename Fin.succ p)) 2 :=
    x.fresh.enlarge (max_le le_rfl (fit (by exact sz.trans (by decide)))) le_rfl
  have pair : Pf (P :: (b :: Γ).map (rename Fin.succ)) P 0 := get List.mem_cons_self
  have witness := Row.Rejection.chooseStack G (pad live (by decide)) arg
  have out := (extra b witness).exE (p:=P) (q:=p)
    (ap (extra P un) (pair.right (of_decide_eq_true rfl))) (of_decide_eq_true rfl)
    (Strong.room (by omega))
  have y : Pf ((p :: Γ).map (rename Fin.succ)) (rename Fin.succ p) 0 :=
    get (List.mem_map_of_mem List.mem_cons_self)
  refine .ofProofs ?_ ?_
  · apply out.impI.enlarge _ (by decide)
    simp only [price,depth,K,b]; omega
  · apply (extra R y).impI.allI.impI.enlarge _ (by decide)
    simp only [price,depth,K,R,depth_rename,DecoderLookup.orderedDepth]
    omega

theorem atAll (A : Supplied Γ G s Λ) (live : Pf Γ (.mem σ (s 2)) 0)
    (num : Pf Γ (number a) 0) (nt : Pf Γ (number t) 0) (nx : Pf Γ (number x) 0)
    (tag : Pf Γ (numeralF t 9) 0) (pair : Pf Γ (pairF t x a) 0)
    {p : HF.Formula (n+1)} (sm : depth p ≤ 1024)
    (child : ∀ {Δ : List (HF.Formula (n+2))}, Force.extend (Fin.succ ∘ Fin.succ) Γ Δ →
      Pf Δ (.mem 1 (s 2).succ.succ) 0 → Pf Δ (ordered 1 σ.succ.succ 0) 0 →
      Pf Δ (.mem 0 (s 2).succ.succ) 0 →
      Bi Δ (sat (s 2).succ.succ (s 3).succ.succ x.succ.succ 0)
        (rename Fin.succ p) K d) :
    Bi Γ (sat (s 2) (s 3) a σ) (.all (.imp (.mem 0 (s 2).succ) p)) K
      (max (2^233+24) (max (d+9000) 10000+21)+6) := by
  let H := HF.Formula.mem 0 (s 2).succ
  let R := ordered 1 σ.succ.succ 0
  let T := HF.Formula.mem 0 (s 2).succ.succ
  let Δ := H :: Γ.map (rename Fin.succ)
  let Θ := R :: Δ.map (rename Fin.succ)
  let J := sat (s 2).succ.succ (s 3).succ.succ x.succ.succ 0
  let Q := rename Fin.succ p
  have l := Gate.universal (D:=s 3) A.basis A.ground (pad live (by decide))
    (pad num (by decide)) (pad nt (by decide)) (pad nx (by decide)) tag pair
  have a₀ : depth (sat (s 2) (s 3) a σ) ≤ 2000 := by rw [satDepth];decide
  have b₀ := (onStacksSize (s 2) (s 3) x σ).trans (by decide : 500 ≤ 2000)
  have e := Strong.bind Γ H
  have i := Force.comp e (Strong.bind Δ R)
  have arg : Pf Δ H 0 := get List.mem_cons_self
  have h : Pf Θ (.mem 1 (s 2).succ.succ) 0 := Strong.raise R arg
  have pair : Pf Θ R 0 := get List.mem_cons_self
  have added : Pf Θ T 8448 :=
    liveStack (h:=1) (x:=σ.succ.succ) (τ:=0) (A.ground.map i)
      (pad (carry i live) (by decide)) h pair
  have j := Force.comp i (Force.addContext Θ T)
  have b : Bi (T :: Θ) J Q K d := child j
    (extra T h) (extra T pair) (get List.mem_cons_self)
  have now : Bi Θ J Q K (d+8985) := by
    have sz : rank K J Q ≤ K := by
      simp only [rank,J,Q,price,K,depth,depth_rename,satDepth]
      omega
    apply Bi.ofProofs
    · exact pad ((b.forward.enlarge sz le_rfl).inlineProof added) (by omega)
    · exact pad ((b.backward.enlarge sz le_rfl).inlineProof added) (by omega)
  have r : Bi Δ (.all (.imp R J)) (across 0 σ.succ p) K (d+9000) :=
    now.guard.all
  have q := remove (U:=(s 2).succ) (h:=0) (σ:=σ.succ) (A.ground.map e) (carry e live) arg sm
  have body := bridge r q (by simp only [R,J,depth,satDepth,DecoderLookup.orderedDepth];decide)
    ((acrossSize 0 σ.succ sm).trans (by decide)) (sm.trans (by decide))
  exact bridge (toBi l a₀ b₀) body.guard.all a₀ b₀ (by rw [depth,depth,depth];omega)

end Q5Bounds.Frontend.SetProof.Prepared.Tag
end
