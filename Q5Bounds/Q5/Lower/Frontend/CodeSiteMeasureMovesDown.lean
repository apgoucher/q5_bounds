import Q5Bounds.Q5.Lower.Frontend.CodeSiteRankCollectionFinish
import Q5Bounds.Q5.Lower.Frontend.CodeSiteMeasureMovesGraph

/-! # Downward preservation of the bijection test

The range clause has two witnesses. The first is bounded by its own
membership conjunct before a representative for the second is chosen.
Thus the domain and codomain remain present in the old assignment
at both calls to existential elimination. -/
noncomputable section
namespace Q5Bounds.Frontend.SetProof.Search.Reflection.Operation.Forward.Joint.Lookup.Listing.Collection
open Q5Bounds.Q5.Lower
open LaverWA0 VonNeumannArithmetic
open CodeInduction CodeInduction.ForcedFinish
open GraphKit (depth)
open Force (T pad tr)
open Decide

variable {r : Nat} {B : HF.Formula r} {Ω : List (HF.Formula 1)}
attribute [local irreducible] tr

namespace Cross

open Atoms.EqLogic (memAt)
open private atomicAt from Q5Bounds.Q5.Lower.Frontend.CodeSiteRankTrans
attribute [local irreducible] memAt

private theorem firstShows (i j : Fin r) (small : depth B ≤ 1000) :
    ShowsMember (andF (.mem i j) B) i j (3*T) := by
  intro n Γ w p σ s v _ yes
  have m := firstAt s.order v (of_decide_eq_true rfl) small yes
  rw [atomicAt] at m
  exact pad m (by decide)

private theorem totalDown (g a b : Fin r) (i j : Fin (r+2)) :
    Down (.all (.imp (.mem 0 a.succ)
      (ex (andF (.mem 0 b.succ.succ) (entry g.succ.succ i j))))) (36*T) := by
  intro n Γ α D S p c σ s pt ns yes
  have guard : Guard (andF (.mem 0 b.succ.succ) (entry g.succ.succ i j)) :=
    guardShows (j:=b.succ) (firstShows (B:=entry g.succ.succ i j) 0 b.succ.succ (of_decide_eq_true rfl)) (by decide)
  exact pad (downAll (downImp (upMem 0 a.succ)
    (downEx guard (downAnd (downMem 0 b.succ.succ) (downEntry g.succ.succ i j)
      (of_decide_eq_true rfl)) (of_decide_eq_true rfl))
      (of_decide_eq_true rfl)) (of_decide_eq_true rfl) s pt ns yes) (by decide)

private def rangeAt (g a b : Fin r) : HF.Formula r :=
  .all (.imp (.mem 0 g.succ) (ex (ex (andF (.mem 1 a.succ.succ.succ)
      (andF (.mem 0 b.succ.succ.succ) (VonNeumannArithmetic.ordered 1 0 2))))))

private theorem rangeDown (g a b : Fin r) : Down (rangeAt g a b) (36*T) := by
  intro n Γ α D S p c σ s pt ns yes
  let O := VonNeumannArithmetic.ordered (1 : Fin (r+3)) 0 2
  let P := andF (.mem 0 b.succ.succ.succ) O
  let Q := andF (.mem 1 a.succ.succ.succ) P
  have hx : Guard (ex Q) :=
    guardShows (j:=a.succ)
      (ShowsMember.existsAt (G:=Q) (i:=(0 : Fin (r+2))) (j:=a.succ.succ)
        (firstShows (B:=P) 1 a.succ.succ.succ (of_decide_eq_true rfl)) (of_decide_eq_true rfl))
      (by decide)
  have hy : Guard Q :=
    guardShows (j:=b.succ.succ)
      (ShowsMember.right (A:=.mem 1 a.succ.succ.succ)
        (firstShows (B:=O) 0 b.succ.succ.succ (of_decide_eq_true rfl)) (of_decide_eq_true rfl))
      (by decide)
  have body : Down Q (34*T) :=
    Down.raise (downAnd (downMem 1 a.succ.succ.succ)
      (downAnd (downMem 0 b.succ.succ.succ) (downOrdered 1 0 2)
        (of_decide_eq_true rfl)) (of_decide_eq_true rfl)) (by decide)
  exact pad (downAll (downImp (upMem 0 g.succ)
    (downEx hx (downEx hy body (of_decide_eq_true rfl)) (of_decide_eq_true rfl))
    (of_decide_eq_true rfl)) (of_decide_eq_true rfl) s pt ns yes) (by decide)

private theorem singleDown (g : Fin r) (i j u v x y : Fin (r+3)) :
    Down (.all (.all (.all (.imp (entry g.succ.succ.succ i j)
      (.imp (entry g.succ.succ.succ u v) (.eq x y)))))) (38*T) := by
  intro n Γ α D S p c σ s pt ns yes
  exact pad (downAll (downAll (downAll
    (downImp (upEntry g.succ.succ.succ i j)
      (downImp (upEntry g.succ.succ.succ u v) (downEq x y) (of_decide_eq_true rfl))
      (of_decide_eq_true rfl)) (of_decide_eq_true rfl)) (of_decide_eq_true rfl))
      (of_decide_eq_true rfl) s pt ns yes) (by decide)

theorem downBijection (g a b : Fin r) : Down (Superhuge.bijective g a b) (39*T) := by
  intro n Γ α D S p c σ s pt ns yes
  exact pad (downAnd
    (downAnd (singleDown g 2 1 2 0 1 0)
      (downAnd (totalDown g a b 1 0) (rangeDown g a b) (of_decide_eq_true rfl))
      (of_decide_eq_true rfl))
    (downAnd (totalDown g b a 0 1) (singleDown g 2 0 1 0 2 1)
      (of_decide_eq_true rfl)) (of_decide_eq_true rfl)
    s pt ns yes) (by decide)

theorem downBij (paid : Payment Ω) : DownBij Ω := by
  intro n Γ α e W M L S a D p c desc q σ live yes
  have s : State Γ α D S := ⟨⟨Ω,W,M,L,paid,e,a⟩,desc,⟨σ 0,live 0⟩⟩
  exact pad (Down.take (downBijection (0 : Fin 3) 1 2) (σ:=σ) (by decide +kernel)
    s q live yes) (by decide)

end Cross

end Q5Bounds.Frontend.SetProof.Search.Reflection.Operation.Forward.Joint.Lookup.Listing.Collection
end
