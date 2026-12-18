import Q5Bounds.Q5.Lower.Frontend.CodeSetOrderPairs
import Q5Bounds.Q5.Lower.Frontend.CodeSetReplay

/-! # A low-rank proof of ordered-pair existence

Start with two free slots. Adjoin the singleton of x, the doubleton
of x and y, and their doubleton. In the last context these witnesses
occupy slots 2, 1 and 0. The proof uses only Pairing.
-/
noncomputable section
namespace Q5Bounds.Frontend.SetProof.GraphCollect
open LaverWA0 VonNeumannArithmetic
open SetArithmetic (rename)
open Q5Bounds.Frontend.SetProof.Order (pairs pairLaw)

private theorem rawDoubleton {n : Nat} {Δ : List (HF.Formula n)}
    (h : pairLaw n ∈ Δ) (x y : Fin n) :
    Deriv Δ (ex (doubleton x.succ y.succ 0)) 512 4 := by
  have a : Deriv Δ (.all (.all (ex (doubleton 2 1 0)))) 0 0 := .hyp h
  exact ((a.allE x).allE y).enlarge (of_decide_eq_true rfl) le_rfl

theorem setPairs (x y : Fin 2) : Deriv [pairLaw 2] (pairs x y) 512 228 := by
  let A := doubleton x.succ x.succ 0
  let B := doubleton x.succ.succ y.succ.succ 0
  let C : HF.Formula 5 := doubleton 2 1 0
  let Δ := [A,pairLaw 3]
  let Ξ := [B,rename Fin.succ A,pairLaw 4]
  let Θ := C :: Ξ.map (rename Fin.succ)
  have held (p : HF.Formula 5) (i : p ∈ Θ) : Deriv Θ p 512 0 :=
    (Deriv.hyp i).enlarge (Nat.zero_le _) le_rfl
  have a := held (doubleton x.succ.succ.succ x.succ.succ.succ 2)
    (.tail _ (.tail _ List.mem_cons_self))
  have b := held (doubleton x.succ.succ.succ y.succ.succ.succ 1) (.tail _ List.mem_cons_self)
  have c := held C List.mem_cons_self
  have z := a.andI (b.andI c (of_decide_eq_true rfl)) (of_decide_eq_true rfl)
  have t : Deriv Θ (ordered x.succ.succ.succ y.succ.succ.succ 0) 512 72 := by
    refine Deriv.exI 2 ?_ (of_decide_eq_true rfl)
    change Deriv Θ (ex (andF (doubleton x.succ.succ.succ.succ x.succ.succ.succ.succ 3)
      (andF (doubleton x.succ.succ.succ.succ y.succ.succ.succ.succ 0) (doubleton 3 0 1)))) 512 60
    exact Deriv.exI 1 z (of_decide_eq_true rfl)
  have j : Deriv Ξ (pairs x.succ.succ y.succ.succ) 512 132 :=
    (rawDoubleton (Δ:=Ξ) (.tail _ (.tail _ List.mem_cons_self)) 1 0).exE
      (q:=pairs x.succ.succ y.succ.succ) (t.exFresh (of_decide_eq_true rfl))
      (of_decide_eq_true rfl) (of_decide_eq_true rfl)
  have i : Deriv Δ (pairs x.succ y.succ) 512 180 :=
    (rawDoubleton (Δ:=Δ) (.tail _ List.mem_cons_self) x.succ y.succ).exE
      (q:=pairs x.succ y.succ) j (of_decide_eq_true rfl) (of_decide_eq_true rfl)
  exact (rawDoubleton (Δ:=[pairLaw 2]) List.mem_cons_self x x).exE (q:=pairs x y) i
    (of_decide_eq_true rfl) (of_decide_eq_true rfl)

end Q5Bounds.Frontend.SetProof.GraphCollect
end
