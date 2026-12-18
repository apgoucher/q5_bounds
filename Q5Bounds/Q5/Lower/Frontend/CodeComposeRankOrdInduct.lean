import Q5Bounds.Q5.Lower.Frontend.CodeComposeRankOrd
import Q5Bounds.Q5.Lower.Frontend.CodeCheckAgreeRows

/-! # Closing the ordinal rank induction

Use the prior induction hypothesis in both directions to identify
the computed output with the ordinal by extensionality.
-/
noncomputable section
namespace Q5Bounds.Frontend.SetProof.Order.Compose.Rho
open Q5Bounds.Q5.Lower
open LaverWA0 VonNeumannArithmetic
open CodeInduction
open SetArithmetic (rename)
open GraphKit (depth)
open Q5Bounds.Theory (ordinalFormula)
open Force (Pf get ap pad carry)
open Line.Ground (inductionF progressiveF beforeF)
variable {n : Nat} {Γ : List (HF.Formula n)} {s u v : Fin n}

private theorem identify (a : FixedPoint) (b : Contained) (eq : EqEnv Γ)
    (ext : closed n (PureZFCore.sentence .extensionality) ∈ Γ)
    (h : Pf Γ (prev s) 0) (o : Pf Γ (ordinalFormula s) 0) (k : Pf Γ (rank s u) 0) :
    Pf Γ (.eq u s) 1055 := by
  let P := HF.Formula.mem 0 u.succ
  let Q := HF.Formula.mem 0 s.succ
  have ass (p : HF.Formula (n+1)) :
      Pf (p :: Γ.map (rename Fin.succ)) p 0 := get List.mem_cons_self
  have j := carry (up Γ) h
  have r := carry (up Γ) k
  have w := carry (up Γ) o
  rw [renPrev] at j
  rw [renRank] at r
  rw [renOrd] at w
  have f := a (x:=0) (eq.next P) (extra P j) (extra P w) (extra P r) (ass P)
  have g := b (x:=0) (eq.next Q) (extra Q j) (extra Q w) (extra Q r) (ass Q)
  have both := ((done f).imp.leftRight (done g).imp).all
  exact ap (Decide.CheckUnique.extAt (get (d:=0) ext) u s) (both (of_decide_eq_true rfl))

private theorem atOrdinal (a : FixedPoint) (b : Contained) (eq : EqEnv Γ)
    (ext : closed n (PureZFCore.sentence .extensionality) ∈ Γ)
    (h : Pf Γ (prev s) 0) : Goal Γ (F s) 1063 := by
  let P := ordinalFormula s
  let Q := rank s.succ 0
  have j := added Q (P :: Γ)
  have m := carry j (extra P h)
  have w : Pf (P::Γ) P 0 := get List.mem_cons_self
  rw [renPrev] at m
  have l := identify (s:=s.succ) (u:=0) a b ((eq.push P).next Q)
    (j _ (.tail _ ext)) m (carry j w) (get List.mem_cons_self)
  exact (done l).imp.all.imp

theorem fixed (a : FixedPoint) (b : Contained) (eq : EqEnv Γ)
    (ext : closed n (PureZFCore.sentence .extensionality) ∈ Γ)
    (h : closed n (inductionF (F 0)) ∈ Γ) : Pf Γ (.all (F 0)) 1500 := by
  let P := prev (0 : Fin (n+1))
  have t := atOrdinal (s:=0) a b (eq.next P) ((added P Γ) _ ext) (get List.mem_cons_self)
  have f := fSize (0 : Fin (n+1))
  have g := fSize (0 : Fin (n+2))
  have i : Pf Γ (.all (.imp (prev 0) (F 0))) 1069 :=
    t.imp.all (by simp only [P,prev,depth]; omega)
  have q : Pf Γ (closed n (inductionF (F 0))) 0 := get h
  simp only [closed,inductionF,progressiveF,beforeF,rename,renF] at q
  have p : Pf Γ ((HF.Formula.all (.imp (prev 0) (F 0))).imp (.all (F 0))) 0 := q
  exact pad (ap p i) (by decide)

end Q5Bounds.Frontend.SetProof.Order.Compose.Rho
end
