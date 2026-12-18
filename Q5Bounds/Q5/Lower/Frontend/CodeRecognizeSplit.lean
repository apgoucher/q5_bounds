import Q5Bounds.Q5.Lower.Frontend.CodeLogicRowTests

/-! # The upper four cases of the arithmetic rule tag

Use numerical trichotomy only once. Below the upper endpoint, each
successor law splits membership into membership and equality.
-/
noncomputable section
namespace Q5Bounds.Frontend.SetProof
open Q5Bounds.Q5.Lower
open LaverWA0 VonNeumannArithmetic
open Q5Bounds.Choice.SetForcing
open CodeInduction
open Source.Forcing Source.Forcing.Arithmetic.Test
open SetArithmetic (rename two three)
open GraphKit (depth depth_and depth_rename)
open private Line.rename_and Line.rename_comp from Q5Bounds.Q5.Lower.Frontend.CodeLineTheory

variable {n m d : Nat} {Γ : List (HF.Formula n)} {s : Fin 6 → Fin n}
namespace Row.Recognize
open Quantified (ax ap push room)
open Children (D cap answer lift up bindSlots)
open GraphKit (depth_ex)
variable {j e h : Nat} {p q r : HF.Formula n}

def compareAt (k u : Fin n) := orF (.mem k u) (orF (.eq k u) (.mem u k))

def comparison (n : Nat) : HF.Formula n :=
  .all ((VonNeumannArithmetic.number 0).imp
    (.all ((VonNeumannArithmetic.number 0).imp (compareAt 1 0))))

theorem compareNumbers {k u : Fin n} (cmp : D Γ (comparison n) d)
    (nk : D Γ (VonNeumannArithmetic.number k) d) (nu : D Γ (VonNeumannArithmetic.number u) d) :
    D Γ (compareAt k u) (d+6) := by
  have a : D Γ ((VonNeumannArithmetic.number k).imp
      (.all ((VonNeumannArithmetic.number 0).imp (compareAt k.succ 0)))) (d+2) :=
    (cmp.allE k).enlarge (of_decide_eq_true rfl) le_rfl
  have b : D Γ ((VonNeumannArithmetic.number u).imp (compareAt k u)) (d+5) :=
    ((ap a nk).allE u).enlarge (of_decide_eq_true rfl) (by omega)
  exact (ap b nu).enlarge le_rfl (by omega)

theorem close (hp : depth p ≤ 2000) (hr : depth r ≤ 2000) (f : D (p :: Γ) r d) :
    D Γ (p.imp r) (d+2) := by
  refine f.impI.enlarge ?_ le_rfl
  simp only [price,depth,cap]
  omega

theorem either (hp : depth p ≤ 32) (hq : depth q ≤ 32) (hr : depth r ≤ 2000)
    (l : D Γ (p.imp r) d) (t : D Γ (q.imp r) e) :
    D Γ ((orF p q).imp r) (max d e+20) := by
  let Δ := r.imp .bot :: orF p q :: Γ
  have f : D (p :: Δ) (p.imp r) d :=
    l.weaken fun _ h => .tail _ (.tail _ (.tail _ h))
  have g : D Δ (q.imp r) e := t.weaken fun _ h => .tail _ (.tail _ h)
  have deny : D Δ (r.imp .bot) 0 := ax List.mem_cons_self
  have pick : D Δ ((p.imp .bot).imp q) 0 := ax (.tail _ List.mem_cons_self)
  have np := (ap (Quantified.push p deny) (ap f (ax List.mem_cons_self))).impI
  have z := g.mp (pick.mp np)
  have orSize : depth (orF p q) ≤ 34 := by
    change depth ((p.imp .bot).imp q) ≤ 34
    simp only [depth]
    omega
  apply (deny.mp z).impI.classical.impI.enlarge
  · simp only [price,depth,cap]
    omega
  · omega

private theorem predecessor {x y : Fin n} (k : Fin n) (suc : D Γ (successor x y) d)
    (hr : depth r ≤ 2000)
    (left : D Γ ((HF.Formula.mem k x).imp r) e) (right : D Γ ((HF.Formula.eq k x).imp r) h) :
    D Γ ((HF.Formula.mem k y).imp r) (max d (max e h)+32) := by
  let P := HF.Formula.mem k y
  let Q := orF (.mem k x) (.eq k x)
  have z : D Γ (andF (P.imp Q) (Q.imp P)) (d+2) :=
    (suc.allE k).enlarge (of_decide_eq_true rfl) le_rfl
  have cut := z.left (of_decide_eq_true rfl)
  have next := either (of_decide_eq_true rfl) (of_decide_eq_true rfl) hr left right
  have b := ap (Quantified.push P cut) (ax List.mem_cons_self)
  exact (close (of_decide_eq_true rfl) hr (ap (Quantified.push P next) b)).enlarge le_rfl (by omega)

/-- Given the four possible equality branches, the initial branch,
and a contradiction above the upper endpoint, derive the conclusion
at the original tag. -/
theorem finiteTag {k a b c u : Fin n} (hr : depth r ≤ 2000)
    (cmp : D Γ (comparison n) d) (nk : D Γ (VonNeumannArithmetic.number k) d)
    (nu : D Γ (VonNeumannArithmetic.number u) d)
    (ab : D Γ (successor a b) d) (bc : D Γ (successor b c) d) (cu : D Γ (successor c u) d)
    (bad : D (.mem u k :: Γ) .bot d)
    (initial : D (.mem k a :: Γ) r d)
    (mp : D (.eq k a :: Γ) r d)
    (gen : D (.eq k b :: Γ) r d)
    (weak : D (.eq k c :: Γ) r d)
    (subst : D (.eq k u :: Γ) r d) : D Γ r (d+168) := by
  have excluded : D (.mem u k :: Γ) r (d+10) := by
    apply (Quantified.push (r.imp .bot) bad).impI.classical.enlarge
    · simp only [price,depth,cap]; omega
    · omega
  have e₁ := predecessor k ab hr (close (of_decide_eq_true rfl) hr initial)
    (close (of_decide_eq_true rfl) hr mp)
  have e₂ := predecessor k bc hr e₁ (close (of_decide_eq_true rfl) hr gen)
  have e₃ := predecessor k cu hr e₂ (close (of_decide_eq_true rfl) hr weak)
  have e₄ := either (of_decide_eq_true rfl) (of_decide_eq_true rfl) hr
    (close (of_decide_eq_true rfl) hr subst) (close (of_decide_eq_true rfl) hr excluded)
  have g := either (of_decide_eq_true rfl) (of_decide_eq_true rfl) hr e₃ e₄
  exact (ap g (compareNumbers cmp nk nu)).enlarge le_rfl (by omega)

end Row.Recognize
end Q5Bounds.Frontend.SetProof
end
