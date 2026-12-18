import Q5Bounds.Q5.Lower.Frontend.CodeRowPropBinary
import Q5Bounds.Q5.Lower.Frontend.CodeRowLayout

/-! # The equations at the formula addresses in a propositional row

Each connective contributes one equivalence and every occurrence of
a subformula reads its assigned slot. These equations are independent
of the truth assignment used by the verifier.
-/
noncomputable section
namespace Q5Bounds.Frontend.SetProof.Row.Propositional
open Q5Bounds.Q5.Lower
open LaverWA0 VonNeumannArithmetic
open CodeInduction
open SetArithmetic (rename)
open GraphKit (depth depth_and depth_rename depth_ex)
open MatrixEval.RejectPath
open Children (D cap bindSlots)
variable {n m d e : Nat} {Γ : List (HF.Formula n)}
  {p q : HF.Formula n} {t : Pattern → HF.Formula n}

def law (p q : HF.Formula n) := andF (p.imp q) (q.imp p)

def equations (t : Pattern → HF.Formula n) : Tree → HF.Formula n
  | .x | .y | .z => tick
  | .const v => signed v (t (Tree.const v).code)
  | .neg u => andF (law (t (Tree.neg u).code) ((t u.code).imp .bot)) (equations t u)
  | .bin op u v =>
    andF (law (t (Tree.bin op u v).code) (combine op (t u.code) (t v.code)))
      (andF (equations t u) (equations t v))

theorem lawSize (hp : depth p ≤ 800) (hq : depth q ≤ 810) : depth (law p q) ≤ 814 := by
  simp only [law,depth_and,depth]
  omega

theorem signedSize (a : Bool) (hp : depth p ≤ 800) : depth (signed a p) ≤ 801 := by
  cases a <;> simp only [signed,Bool.false_eq_true,↓reduceIte,depth] <;> omega

theorem eqnSize (low : Small t) (u : Tree) :
    depth (equations t u) ≤ 814 + 6*u.height := by
  induction u with
  | x | y | z => exact of_decide_eq_true rfl
  | const v => exact (signedSize v (low _)).trans (by omega)
  | neg u ih =>
    have h := lawSize (low (Tree.neg u).code)
      (q:=(t u.code).imp .bot) (by have := low u.code; rw [depth,depth]; omega)
    rw [equations,depth_and,Tree.height]
    omega
  | bin op u v ih jh =>
    have h := lawSize (low (Tree.bin op u v).code) (combineDepth op (low u.code) (low v.code))
    rw [equations,depth_and,depth_and,Tree.height]
    omega

theorem eqnRoom (h : depth p ≤ 1000) : price p ≤ cap := by unfold price cap; omega

private theorem readSign (a : Bool) (hp : depth p ≤ 800) (hq : depth q ≤ 810)
    (h : D Γ (law p q) d) (y : D Γ (signed a q) e) :
    D Γ (signed a p) (max d e+28) := by
  have r := eqnRoom ((lawSize hp hq).trans (by decide))
  cases a with
  | true => exact ((h.right r).mp y).enlarge (max_le le_rfl le_rfl) (by omega)
  | false =>
    have b : D Γ (q.imp .bot) e := y
    have no := ((b.weaken (Θ:=p :: Γ) (fun _ i => .tail _ i)).mp
      (((h.left r).weaken (Θ:=p :: Γ) (fun _ i => .tail _ i)).mp
        (Deriv.hyp List.mem_cons_self))).impI
    apply no.enlarge
    · simp only [price,depth,cap]; omega
    · omega

open private negSigned from Q5Bounds.Q5.Lower.Frontend.CodeRowPropBinary

private theorem readNeg (a : Bool) (hp : depth p ≤ 800) (hq : depth q ≤ 800)
    (h : D Γ (law p (q.imp .bot)) d) :
    D Γ ((signed a q).imp (signed (!a) p)) (d+40) := by
  have y : D (signed a q :: Γ) (signed a q) 0 :=
    (Deriv.hyp List.mem_cons_self).enlarge (Nat.zero_le _) le_rfl
  have b := negSigned a hq y
  have v := readSign (!a) hp (by rw [depth,depth]; omega)
    (h.weaken (Θ:=signed a q :: Γ) (fun _ i => .tail _ i)) b
  apply v.impI.enlarge
  · have := signedSize a hq
    have := signedSize (!a) hp
    simp only [price,depth,cap]; omega
  · omega

private theorem readBin {r : HF.Formula n} (op : Nat) (a b : Bool)
    (hr : depth r ≤ 800) (hp : depth p ≤ 800) (hq : depth q ≤ 800)
    (h : D Γ (law r (combine op p q)) d)
    (s : D (signed b q :: signed a p :: Γ)
      (signed (Tree.binary op a b) (combine op p q)) 100) :
    D Γ ((signed a p).imp ((signed b q).imp (signed (Tree.binary op a b) r))) (d+132) := by
  have x := readSign (Tree.binary op a b) hr (combineDepth op hp hq)
    (h.weaken (Θ:=signed b q :: signed a p :: Γ) (fun _ i => .tail _ (.tail _ i))) s
  have := signedSize a hp
  have := signedSize b hq
  have := signedSize (Tree.binary op a b) hr
  apply x.impI.impI.enlarge
  · simp only [price,depth,cap]; omega
  · omega

theorem checksOfEquations (low : Small t) (a b c : Bool)
    (u : Tree) (height : u.height ≤ 4) (h : D Γ (equations t u) d) :
    D Γ (checksAt t a b c u) (d+180+96*u.height) := by
  induction u generalizing d with
  | x | y | z => exact h.enlarge le_rfl (by omega)
  | const v =>
    have y := h.weaken (Θ:=tick :: Γ) (fun _ i => .tail _ i)
    have := signedSize v (low (Tree.const v).code)
    apply y.impI.enlarge
    · simp only [price,depth,cap,tick,equations]; omega
    · omega
  | neg u ih =>
    have he := eqnRoom ((eqnSize low (.neg u)).trans (by omega))
    have ht := eqnRoom ((traceDepth low a b c (.neg u)).trans (by omega))
    rw [equations] at h he
    rw [Tree.height] at height ⊢
    rw [checksAt] at ht ⊢
    have z := readNeg (u.value a b c) (low (Tree.neg u).code) (low u.code) (h.left he)
    exact (z.andI (ih (by omega) (h.right he)) ht).enlarge le_rfl (by omega)
  | bin op u v ih jh =>
    have he := eqnSize low (.bin op u v)
    have ht := traceDepth low a b c (.bin op u v)
    rw [equations] at h he
    rw [checksAt] at ht ⊢
    rw [Tree.height] at he ht height ⊢
    have h₁ := eqnRoom (he.trans (by omega))
    have h₂ := eqnRoom (ht.trans (by omega))
    rw [depth_and] at he ht
    have w := h.right h₁
    have lp := low u.code
    have lq := low v.code
    have z := readBin op (u.value a b c) (v.value a b c)
      (low (Tree.bin op u v).code) lp lq (h.left h₁) (binarySigned op _ _ lp lq)
    have l := ih (by omega) (w.left (eqnRoom (by omega)))
    have r := jh (by omega) (w.right (eqnRoom (by omega)))
    exact (z.andI (l.andI r (eqnRoom (by omega))) h₂).enlarge le_rfl (by omega)

private theorem blockI {u : Bool → HF.Formula n}
    (size : depth (block u) ≤ 851) (h : ∀ i, D Γ (u i) d) : D Γ (block u) (d+24) :=
  ((h true).andI (h false) (eqnRoom (size.trans (by decide)))).enlarge le_rfl (by omega)

private theorem below {u : Bool → HF.Formula n} (size : depth (block u) ≤ 851) (a : Bool) :
    depth (u a) ≤ 851 := by
  rw [block,depth_and] at size
  cases a <;> omega

theorem tableOfEquations (low : Small t) (u : Tree) (height : u.height ≤ 4)
    (h : D Γ (equations t u) d) : D Γ (table t u) (d+636) := by
  have s := tableDepth low u height
  refine blockI (d:=d+612) s ?_
  intro a
  refine blockI (d:=d+588) (below s a) ?_
  intro b
  refine blockI (d:=d+564) (below (below s a) b) ?_
  intro c
  exact (checksOfEquations low a b c u height h).enlarge le_rfl (by omega)

end Q5Bounds.Frontend.SetProof.Row.Propositional
end
