import Q5Bounds.Q5.Lower.Frontend.CodeComposeRankOrd

/-! # Every member of an ordinal lies in its computed rank

Read the rank contributed by the member. The induction hypothesis identifies
this contribution with the member itself, so equality transports membership.
-/
noncomputable section
namespace Q5Bounds.Frontend.SetProof.Order.Compose.Rho
open Q5Bounds.Q5.Lower
open LaverWA0 VonNeumannArithmetic
open GraphKit (depth depth_and depth_ex)
open Force (Pf get ap pad carry)
open SetArithmetic (rename)
open Q5Bounds.Theory (ordinalFormula)
variable {n : Nat} {Γ : List (HF.Formula n)} {s t u : Fin n}

theorem prevEq (p : Pf Γ (prev s) 0) (o : Pf Γ (ordinalFormula s) 0)
    (h : Pf Γ (.mem t s) 24) (a : Pf Γ (rank t u) 60) : Pf Γ (.eq u t) 160 := by
  have sz : depth (prev s) ≤ 430 := by
    have := fSize (0 : Fin (n+1))
    simp only [prev,depth]; omega
  have i := (Hit.mk p sz).atSlot t
  rw [rename,rename,renF] at i
  have j := ((i.ap h).ap (ordinalDown o h)).atSlot u
  rw [rename,renRank,rename] at j
  exact pad (j.ap a).pf (by decide)

theorem contained : Contained := by
  intro n Γ s u x eq p o a h
  have sz : depth (gain x u) ≤ 430 := by
    rw [gain,depth_ex,depth_and,depth]; have := rankSize x.succ 0; omega
  have r := Hit.mk (lower eq a h) sz
  let b := andF (rank x.succ 0) (.mem 0 u.succ)
  have i := added b Γ
  have l := carry i p
  have m := carry i o
  rw [renPrev] at l
  rw [renOrd] at m
  have w := prevEq l m (t:=x.succ) (pad (carry i h) (by decide))
    (pad r.opened.left.pf (by decide))
  have e := eq.next b
  have z := ap (e.mem w (e.refl u.succ)) r.opened.right.pf
  exact pad (r.elim (p:=.mem x u) (done z) (of_decide_eq_true rfl)) (by decide)

end Q5Bounds.Frontend.SetProof.Order.Compose.Rho
end
