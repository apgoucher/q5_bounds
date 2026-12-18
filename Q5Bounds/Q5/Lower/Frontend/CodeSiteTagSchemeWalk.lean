import Q5Bounds.Q5.Lower.Frontend.CodeRowShiftUnder

/-! # Introducing and opening live assignment stacks

Universal introduction must accept the caller's actual stack. Its
membership in the universe follows from the ordered pair equation.
Existential elimination keeps the two supplied addresses together.
-/
noncomputable section
namespace Q5Bounds.Frontend.SetProof.Prepared.Tag.Scheme.Walk
open Q5Bounds.Q5.Lower
open LaverWA0 VonNeumannArithmetic
open CodeInduction Row Row.Rejection
open SetArithmetic (rename)
open GraphKit (depth depth_ex depth_and depth_rename)
open Strong (Pf pad get carry extra)
open MP (sat satMap satDepth)
open HistoryAgreement.Graph (Ground)
open Gate (atSomeStack atSomeStackSize)
open DecoderLookup (orderedDepth)
open Row.Unary.Alignment (takeBoth)
open private Row.Rejection.chooseStack from Q5Bounds.Q5.Lower.Frontend.CodeRowDecoderStack
open private Line.rename_comp from Q5Bounds.Q5.Lower.Frontend.CodeLineTheory
variable {n d : Nat} {Γ : List (HF.Formula n)} {U D x t h : Fin n} {Q : HF.Formula n}

theorem allI (G : Ground Γ U) (live : Pf Γ (.mem t U) 0)
    (go : ∀ {m : Nat} {Δ : List (HF.Formula m)} {f : Fin n → Fin m},
      Force.extend f Γ Δ → ∀ h v, Pf Δ (.mem h (f U)) 0 → Pf Δ (ordered h (f t) v) 0 →
      Pf Δ (.mem v (f U)) 0 → Pf Δ (sat (f U) (f D) (f x) v) d) :
    Pf Γ (onStacks U D x t) (d+20000) := by
  refine pad (vary (d:=8192+d) G (pad live (by decide)) ?_) (by omega)
  intro m Δ f j a v la order lv
  let P := HF.Formula.mem v (f U)
  have u := Force.comp j (Force.addContext Δ P)
  exact (go (f:=f) u a v (extra P la) (extra P order) (get List.mem_cons_self)).inlineProof lv

theorem withStack (G : Ground Γ U) (live : Pf Γ (.mem t U) 0)
    (lh : Pf Γ (.mem h U) 0) (sm : depth Q ≤ 500)
    (go : ∀ {m : Nat} {Δ : List (HF.Formula m)} {f : Fin n → Fin m},
      Force.extend f Γ Δ → ∀ v, Pf Δ (ordered (f h) (f t) v) 0 →
      Pf Δ (.mem v (f U)) 0 → Pf Δ (rename f Q) d) :
    Pf Γ Q (d+20000) := by
  have a := Row.Rejection.chooseStack G (pad live (by decide)) lh
  refine pad (takeBoth (d:=d) (Q:=Q) a (by
    simp only [depth_ex,depth_and,depth,orderedDepth]
    decide) (by omega) ?_) (by omega)
  intro Δ e l o
  exact go e 0 o l

theorem withSome (p : Pf Γ (atSomeStack U D x t) 0) (sm : depth Q ≤ 500)
    (go : ∀ {m : Nat} {Δ : List (HF.Formula m)} {f : Fin n → Fin m},
      Force.extend f Γ Δ → ∀ h v, Pf Δ (.mem h (f U)) 0 → Pf Δ (ordered h (f t) v) 0 →
      Pf Δ (sat (f U) (f D) (f x) v) 0 → Pf Δ (rename f Q) d) :
    Pf Γ Q (d+20000) := by
  refine pad (takeBoth (Q:=Q) (d:=0+d+100) p ((atSomeStackSize ..).trans (by decide))
    (by omega) ?_) (by omega)
  intro Δ j l o
  refine takeBoth (d:=d) (Q:=rename Fin.succ Q) o (by
    simp only [depth_ex,depth_and,orderedDepth,satDepth]
    decide) (by rw [depth_rename]; omega) ?_
  intro Θ e order w
  rw [Line.rename_comp]
  exact go (Force.comp j e) 1 0 (carry e l) order w

end Q5Bounds.Frontend.SetProof.Prepared.Tag.Scheme.Walk
end
