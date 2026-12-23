import Q5Bounds.Q5.Lower.Frontend.ForcingGraphGapData
import Q5Bounds.Q5.Lower.Two.Pair

/-! Introduce and eliminate a provable two-step graph edge.
The intermediate variable is fresh. The two edges are usable as
zero-height hypotheses inside the elimination. -/

noncomputable section
namespace Q5Bounds.Frontend.SetProof.GraphCollect.Assemble.Gap
open Q5Bounds.Q5.Lower
open LaverWA0 VonNeumannArithmetic
open CodeInduction
open SetArithmetic (rename two)
open GraphKit
open Force (Pf K get ap pad extend carry)
open Measure.Pinned (registered image)
variable {n m d h k : Nat} {Γ : List (HF.Formula n)} {Δ : List (HF.Formula m)}
    {f : Fin n → Fin m} {E x y z u v w κ l W R L : Fin n} {p : HF.Formula n}

theorem stepRename (f : Fin n → Fin m) (E x y : Fin n) :
    rename f (twoStep E x y) = twoStep (f E) (f x) (f y) := rfl

theorem introStep (a : Pf Γ (entry E x y) d) (b : Pf Γ (entry E y z) h) :
    Pf Γ (twoStep E x z) (max d h + 36) :=
  Deriv.exI (p:=andF (entry E.succ x.succ 0) (entry E.succ 0 z.succ)) y
    (a.andI b (of_decide_eq_true rfl)) (of_decide_eq_true rfl)

theorem openStep (a : Pf Γ (twoStep E x z) d) (sz : depth p ≤ 750)
    (body : ∀ {m} {Δ : List (HF.Formula m)} {f : Fin n → Fin m}, Force.extend f Γ Δ →
      ∀ y, Pf Δ (entry (f E) (f x) y) 0 → Pf Δ (entry (f E) y (f z)) 0 →
        Pf Δ (rename f p) h) :
    Pf Γ p (max d (h+48)+48) := by
  let b := entry E.succ x.succ 0
  let c := entry E.succ 0 z.succ
  let Ω := andF b c :: Γ.map (rename Fin.succ)
  have q : Pf Ω (andF b c) 0 := get (.head _)
  have i : Force.extend Fin.succ Γ (b :: c :: Ω) :=
    fun _ h => .tail _ (.tail _ (.tail _ (List.mem_map_of_mem h)))
  have r := body i 0 (get (.head _)) (get (.tail _ (.head _)))
  have bc := r.inlineProof (Order.extra c (q.left (of_decide_eq_true rfl)))
  have w := bc.inlineProof (q.right (of_decide_eq_true rfl))
  apply a.exE _ (of_decide_eq_true rfl) (fitsGap (sz.trans (by decide)))
  exact pad w (by omega)

theorem stepSource (a : Pf Γ (twoStep E x y) d) :
    Pf Γ (image E x) (max d 60 + 48) := by
  apply openStep (h:=12) a (of_decide_eq_true rfl)
  intro m Δ f i u xu _
  exact Deriv.exI (p:=entry (f E).succ (f x).succ 0) u xu (of_decide_eq_true rfl)

/-- A fixed point below the last level is below the first level. -/
theorem fixedBefore (test : Pf Γ (registered E (.move (.mem 0 1 : HF.Formula 2))) 0)
    (row : Pf Γ (twoStep E L y) 0) (uu : Pf Γ (entry E u u) 1203)
    (low : Pf Γ (.mem u y) 1330) : Pf Γ (.mem u L) 1500 := by
  apply pad (openStep row (p:=.mem u L) (h:=1340) (of_decide_eq_true rfl) ?_) (by decide)
  intro m Ω f i x a b
  have t := renLaw _ i test
  have u' : Pf Ω (entry (f E) (f u) (f u)) 1203 := carry i uu
  have first := applyTwo (P:=.mem 0 1) (by decide) t u' (pad a (by decide))
  have last := applyTwo (P:=.mem 0 1) (by decide) t u' (pad b (by decide))
  have l : Pf Ω ((HF.Formula.mem (f u) x).imp (.mem (f u) (f L))) 1327 :=
    first.right (of_decide_eq_true rfl)
  have r : Pf Ω ((HF.Formula.mem (f u) (f y)).imp (.mem (f u) x)) 1327 :=
    last.right (of_decide_eq_true rfl)
  exact pad (ap l (ap r (carry i low))) (by decide)

/-- The middle vertex has an outgoing edge. Coveredness puts it
in R, and reflection along E(W)=R puts the first vertex in W. -/
theorem stepInW (test : Pf Γ (registered E (.move (.mem 0 1 : HF.Formula 2))) 0)
    (row : Pf Γ (twoStep E L y) 0) (wr : Pf Γ (entry E W R) 0)
    (back : Pf Γ (covered E R) 0) : Pf Γ (.mem L W) 240 := by
  apply pad (openStep row (p:=.mem L W) (h:=130) (of_decide_eq_true rfl) ?_) (by decide)
  intro m Ω f i x a b
  have t := renLaw _ i test
  have h : Pf Ω (covered (f E) (f R)) 0 := carry i back
  have j : Pf Ω (image (f E) x) 12 :=
    Deriv.exI (p:=entry (f E).succ x.succ 0) (f y) b (of_decide_eq_true rfl)
  have xr : Pf Ω (.mem x (f R)) 13 :=
    ap (u:=image (f E) x) (v:=.mem x (f R))
      ((h.allE x).enlarge (of_decide_eq_true rfl) le_rfl) j
  have right := applyTwo (P:=.mem 0 1) (by decide) t a
    (show Pf Ω (entry (f E) (f W) (f R)) 0 from carry i wr)
  have l : Pf Ω ((HF.Formula.mem x (f R)).imp (.mem (f L) (f W))) 124 :=
    right.right (of_decide_eq_true rfl)
  exact pad (ap l xr) (by decide)

end Q5Bounds.Frontend.SetProof.GraphCollect.Assemble.Gap
end
